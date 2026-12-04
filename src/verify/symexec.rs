//! Symbolic execution of one flow body (action branch or event handler) for the unbounded
//! per-row checks: invariant preservation, dead branches, idempotency and liveness edges.
//!
//! Memory model. The rows a flow touches are *slots*: distinct database rows, each with an id,
//! its values at the start of the current transaction window (`pre`) and its current values.
//! A name in the flow (parameter, queried/looped/upserted row, call result) is a *handle*: a
//! choice of exactly one slot, either one of the earlier slots of its type (it is the same row
//! as an earlier handle) or a new slot of its own. Rows reached through a `ref` field are
//! handles whose choice is fixed by comparing the reference with the slots' ids. Aliasing is
//! therefore modelled exactly, but a slot's value only depends on the writes that may target
//! it, never on how the other handles alias each other: the solver does not have to enumerate
//! partitions of the handles.
//!
//! Control flow. The arms of an `if` run from the same state and are merged afterwards with
//! one `ite` per changed cell; inside an arm values stay plain expressions. `return` ends the
//! path: later statements of the arm are skipped and the merge keeps the returned path's state.
//!
//! Transactions. Rules must hold whenever a top-level `tx` commits (and at the end of the
//! flow, for writes outside any transaction), checked with only the `assume`s made so far: a
//! later statement cannot undo a commit. Between transactions other flows run, so at the start
//! of every top-level `tx` after the flow has read or written rows, the database is a new
//! arbitrary state satisfying the rules (`rebase`): values the flow read earlier are stale.
//! Within a transaction, reads are consistent (the transaction's snapshot).
//!
//! Further effects: `for` loops (inductively, see `exec_loop`), `call`s (through a summary of
//! the cells the callee may write, see `effects`), `delete R by(...)` (deletes any rows of R),
//! and relations, group membership and quantifiers in conditions as unknown but deterministic
//! values.

mod constraints;
mod effects;
mod solving;
mod write_steps;

use std::collections::HashMap;
use std::rc::Rc;

use super::{Val, Verifier};
use crate::ast::*;
use crate::smt::{cancellation, BoolExpr, LinExpr, Model, SatResult};
use constraints::{same_bool, same_val, ConstraintStore, StoreMark};
pub(super) use constraints::iff;
pub(super) use effects::Cell;
pub(super) use effects::BodyEffects;
use effects::{field_cell_of, resource_type};
use write_steps::WriteStep;

/// Rules that read other rows are assumed on rows reached while assuming the rules of other
/// rows (each assumption may reach further rows) up to this many references deep, and beyond it
/// as long as the chain of references has not come back to a type: a chain through distinct
/// types ends, while a rule following its own type's references (`o.boss.limit >= o.limit`)
/// would bind rows forever. The flow reading a row assumes its rules anyway. Row-local rules are
/// assumed on every row; see `assume_rules_on_pre` and `assume_rules_on_rows_read`.
const MAX_ASSUMPTION_DEPTH: usize = 2;

/// How many rows one run assumes reference-following rules on beyond `MAX_ASSUMPTION_DEPTH`.
/// Rows fan out (three references per type, six types: 729 rows at the end of the chain), so
/// past this the rules of further rows are only assumed when the flow reads them or a finding
/// needs them (`confirm_finding`), and the run says so (`assumptions_cut`).
const MAX_DEEP_ASSUMED_ROWS: usize = 32;

/// How many new rows a rebase may bind re-assuming the rules of rows that only rule
/// assumptions bound; the remaining such rows' reference-following rules are deferred.
const MAX_REBASE_BOUND_ROWS: usize = 64;

/// How many more deep rows `confirm_finding` may assume rules on to confirm one finding:
/// past them the check is reported as undecided rather than as a finding.
const MAX_CONFIRMATION_ROWS: usize = 256;

/// A `forall v: R => body(v)` conjunct of a rule. The body may read other rows through `ref`
/// fields, relations and groups, but contains no nested quantifier.
pub(super) struct InvariantRule {
    pub name: String,
    pub var: String,
    pub ridx: usize,
    pub body: Expr,
    /// The body only reads `var`'s own fields, so it can be assumed on any single row's values.
    pub row_local: bool,
    /// `(type, cell)` for every cell the body reads, plus the existence of every read type: the
    /// rule's truth on a row can only change when one of these changes.
    pub read_cells: Vec<(usize, Cell)>,
    /// Types the body reads through references (not through `var` itself).
    pub foreign_types: Vec<usize>,
}

impl InvariantRule {
    pub fn new(name: &str, var: &str, ridx: usize, body: &Expr, row_local: bool) -> Self {
        let mut read_cells = Vec::new();
        collect_read_cells(body, &mut read_cells);
        let mut read_types = vec![ridx];
        for &(t, _) in &read_cells {
            push_unique(&mut read_types, t);
        }
        for &t in &read_types {
            if !read_cells.contains(&(t, Cell::Alive)) {
                read_cells.push((t, Cell::Alive));
            }
        }
        let mut foreign_types = Vec::new();
        collect_reference_read_types(body, var, &mut foreign_types);
        InvariantRule {
            name: name.to_string(),
            var: var.to_string(),
            ridx,
            body: body.clone(),
            row_local,
            read_cells,
            foreign_types,
        }
    }

    /// Can a change of `cell` on a row of type `ridx` change whether the rule holds?
    fn reads(&self, ridx: usize, cell: Cell) -> bool {
        self.read_cells.contains(&(ridx, cell))
    }
}

/// What the invariant check may assume across a `call` or a loop (see `begin_havoc`): a
/// callee or loop body keeps a rule only once checked to preserve it on its own.
#[derive(Clone, Default)]
pub(super) struct Hypotheses {
    /// Per action: for each rule, whether every flow of the action was proven to preserve it.
    /// An action missing here (not checked yet, a call cycle) keeps only the row-local rules.
    pub preserved_by_action: HashMap<String, Vec<bool>>,
    /// `(loop, rule)`: one iteration of the loop at that location was not proven to preserve
    /// the rule (the flow is run again without assuming it there).
    pub loop_breaks: Vec<(SrcLoc, usize)>,
}

/// One executable body: an action branch or an event handler.
pub(super) struct Flow {
    pub subject: String,
    pub branch: String,
    pub params: Vec<ParamDecl>,
    /// Event handlers only run while their primary resource is in the handled state.
    pub entry_state: Option<(String, usize)>,
    pub body: Vec<Stmt>,
}

/// What a duplicate delivery of an event runs: the handler for the state its primary row is in
/// by then, which need not be the handler the first delivery ran.
pub(super) struct EventDispatch {
    pub primary: String,
    /// `(state index, handler body)`; states without a handler do nothing.
    pub handlers: Vec<(usize, Vec<Stmt>)>,
}

/// The cells of one row.
#[derive(Clone)]
pub(super) struct RowValues {
    pub state: Option<LinExpr>,
    pub fields: Vec<Val>,
    pub alive: BoolExpr,
}

impl RowValues {
    pub fn get(&self, cell: Cell) -> Option<Val> {
        match cell {
            Cell::State => self.state.clone().map(Val::Int),
            Cell::Field(f) => self.fields.get(f).cloned(),
            Cell::Alive => Some(Val::Bool(self.alive.clone())),
        }
    }

    fn set(&mut self, cell: Cell, value: Val) {
        match cell {
            Cell::State => self.state = Some(value.into_int()),
            Cell::Field(f) => self.fields[f] = value,
            Cell::Alive => self.alive = value.into_bool(),
        }
    }

    fn cells(&self) -> Vec<Cell> {
        let state = self.state.is_some().then_some(Cell::State);
        state.into_iter().chain((0..self.fields.len()).map(Cell::Field)).chain([Cell::Alive]).collect()
    }
}

/// One database row the flow may touch.
struct RowSlot {
    ridx: usize,
    /// The name of the handle that introduced the row (for findings).
    name: String,
    id: LinExpr,
    /// Values at the start of the current transaction window (see `rebase`), satisfying the rules.
    pre: RowValues,
    cur: RowValues,
    /// Changes whenever `cur` or `pre` changes (keys the read cache and branch merges).
    stamp: u64,
    created: bool,
    /// Bound through a reference value: its id is that value, and other reference rows of its
    /// type with an equal id are copies of the same row (see `bind_reference`).
    by_reference: bool,
    /// The rules that read other rows were assumed on `pre` too (not only the row-local
    /// ones): false for rows bound beyond `MAX_ASSUMPTION_DEPTH` until the flow reads them
    /// (`assume_rules_on_rows_read`).
    pre_fully_assumed: bool,
    /// Why the reference-following rules of `pre` were not assumed although the row's chain
    /// of types allowed it. Assumed once the flow reads the row; an answer whose question
    /// involves the row is confirmed with them first (`confirm_finding`).
    skipped_rules: Option<SkippedRules>,
    /// Bound while assuming the rules of another row (a row a rule reaches through a
    /// reference), not by the flow: see `rebase`.
    bound_by_rules: bool,
    /// Values when the slot was allocated: what an `if` arm that did not allocate it starts from.
    initial: (RowValues, u64),
    /// Where each cell was last assigned or havocked, most recent last (for blame).
    last_writes: Vec<(Cell, SrcLoc)>,
    /// Cells a write through a handle changed since the window start (see
    /// `match_earlier_copies_now`).
    handle_written: Vec<Cell>,
    /// Cells a statement of the flow itself (not a havoc) wrote since the window start, on
    /// this row or where a handle written may be this row (see `untouched_by_flow`).
    flow_written: Vec<Cell>,
    /// A checkpoint since the window start did not prove the row valid (see
    /// `note_may_break_rules`).
    may_break_rules: bool,
    /// `(guard, formula)`: formulas known to hold on the row's values (the filter that selected
    /// it) wherever the row is used, provided the selecting statement ran (`guard`): for ruling
    /// out aliases cheaply (`select_row`).
    facts: Vec<(BoolExpr, BoolExpr)>,
    /// `(guard, value, constant)`: the field value `value` was `constant` when the row was
    /// selected by a `by(field == constant)` filter under `guard`. The same facts as `facts`,
    /// kept apart so the common keyed query is ruled out without a solver call (a flow with
    /// thousands of `by(k == N)` queries compares every pair).
    known_constants: Vec<(BoolExpr, LinExpr, i64)>,
    /// For a reference row that took over the values of earlier copies written through a
    /// handle when it was bound (`match_earlier_copies_now`): its values before that, and each
    /// such copy with the values it had then. A path that never bound the row (another `if`
    /// arm, a loop that did not run) takes the copies' values on that path instead
    /// (`values_where_unbound`).
    took_over: Option<(RowValues, Vec<(usize, RowValues)>)>,
    /// Where the slot is a row of its own (`None`: always). For a handle's own row when the
    /// handle may also be an earlier row: "the handle chose this row"; for a reference row:
    /// "the id is none of the rows the reference was compared with". Elsewhere the slot is a
    /// phantom, a stale duplicate of another slot's row: other handles may only choose it, and
    /// rule checks only look at it, where this holds.
    introduced_by: Option<BoolExpr>,
}

impl RowSlot {
    fn note_write(&mut self, cell: Cell, loc: SrcLoc) {
        self.last_writes.retain(|(c, _)| *c != cell);
        self.last_writes.push((cell, loc));
    }

    fn note_handle_write(&mut self, cell: Cell) {
        if !self.handle_written.contains(&cell) {
            self.handle_written.push(cell);
        }
    }
}

/// A name for "one of these rows": `(slot, chosen)` pairs, exactly one of which is chosen.
struct Handle {
    ridx: usize,
    options: Vec<(usize, BoolExpr)>,
    /// The handle's row id, built on first use.
    id: Option<LinExpr>,
}

/// A cell the flow assigned (for comparing the result of a duplicate run).
pub(super) struct CellWrite {
    pub slot: usize,
    pub cell: Cell,
    pub loc: SrcLoc,
}

/// A `.state` assignment, for building the liveness transition graph.
pub(super) struct StateWrite {
    pub ridx: usize,
    pub guard: BoolExpr,
    pub before: LinExpr,
    pub after: LinExpr,
    /// The `assume`s in force when the write commits (only those can rule the transition out).
    pub assumptions_len: Option<usize>,
}

/// An `if` statement with the path guard and the assumptions in force where it is evaluated.
pub(super) struct IfPoint {
    pub loc: SrcLoc,
    pub guard: BoolExpr,
    pub cond: BoolExpr,
    pub assumptions_len: usize,
    pub then_empty: bool,
    pub else_empty: bool,
}

/// Where in the flow every row must satisfy the invariant rules.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Checkpoint {
    /// A top-level transaction commits (or the flow ends).
    Commit,
    /// After one loop iteration from any valid state (the inductive step, see `exec_loop`).
    LoopIteration,
}

/// The outcome of "can rule `rule` fail on some row at this checkpoint?".
pub(super) struct RuleCheck {
    pub rule: usize,
    pub checkpoint: Checkpoint,
    pub loc: SrcLoc,
    pub result: SatResult,
    pub ridx: usize,
    pub row_name: String,
    pub created: bool,
    /// `result` is `Unknown` because confirming a violation needed the rules of more rows
    /// than `confirm_finding` may bind.
    pub rules_cut: bool,
    /// The checked row at the start of its transaction window and at the checkpoint.
    pub before: RowValues,
    pub after: RowValues,
}

#[derive(Clone)]
enum Binding {
    Row(usize),
    Scalar(Val),
}

/// What changed since the last commit point and must be checked at the next one. Kept per
/// cell: a rule is only re-checked when a cell it reads changed (see `InvariantRule::reads`).
#[derive(Clone, Default)]
struct PendingChecks {
    /// `(slot, cell)`: cells of bound rows the flow assigned or havocked.
    dirty_cells: Vec<(usize, Cell)>,
    /// `(type, cell)`: cells changed on some row of the type, bound or not.
    changed_cells: Vec<(usize, Cell)>,
    /// Where the flow last assigned a cell (the location to blame for rows it changed indirectly).
    last_write: Option<SrcLoc>,
    /// Changes made through handles, for proving the checks write by write (`write_steps`).
    steps: Vec<Rc<WriteStep>>,
    /// `(slot, keeps row-local rules)`: rows changed other than by a step.
    changed_without_step: Vec<(usize, bool)>,
    /// Types whose unbound rows a callee or loop changed.
    type_havocs: Vec<usize>,
}

impl PendingChecks {
    fn mark(&mut self, slot: Option<usize>, ridx: usize, cell: Cell) {
        if let Some(s) = slot {
            push_unique_pair(&mut self.dirty_cells, (s, cell));
        }
        push_unique_pair(&mut self.changed_cells, (ridx, cell));
    }

    fn union(&mut self, other: &PendingChecks) {
        for &entry in &other.dirty_cells {
            push_unique_pair(&mut self.dirty_cells, entry);
        }
        for &entry in &other.changed_cells {
            push_unique_pair(&mut self.changed_cells, entry);
        }
        self.last_write = self.last_write.or(other.last_write);
        self.union_steps(other);
    }
}

/// The part of the execution state an `if` arm changes (restored for the next arm, merged after).
#[derive(Clone)]
struct BranchState {
    /// Current values and stamp per slot; slots allocated later start from their `initial`.
    cells: Vec<(RowValues, u64)>,
    /// Whether the path has not returned yet (relative to the arm).
    live: BoolExpr,
    pending: PendingChecks,
    observed: bool,
}

/// A change to every row of a type, also applied to slots allocated afterwards (rows the flow
/// had not bound yet were changed too).
enum TypeWideChange {
    /// The cells became unknown values; rows valid before stay valid (row-local rules).
    Havoc { ridx: usize, cells: Vec<Cell>, guard: BoolExpr },
    /// Rows matching `key` were deleted (`delete R by(key)`).
    Kill { ridx: usize, key: LinExpr, guard: BoolExpr },
}

/// An event a run spawned: its arguments as bound when spawned, and where it was spawned.
pub(super) struct SpawnedEvent {
    pub event: String,
    args: Vec<Binding>,
    guard: BoolExpr,
}

/// The state of a duplicate run (idempotency check).
struct DuplicateRun {
    /// Some `assume` failed: the run stopped there.
    stopped: BoolExpr,
    /// Per slot, the values as of the last commit point the run reached.
    committed: Vec<RowValues>,
}

/// `col == value` in a query's `by(...)`.
struct QueryFilter {
    ridx: usize,
    cell: Cell,
    value: Val,
    expr: Expr,
}

/// Identifies an environment read across a duplicate run: statement location, kind, occurrence.
type EnvKey = (usize, usize, usize, &'static str, usize);

/// A value cached outside the constraint store whose definition lives in the store.
enum CachedDefinition {
    Read((usize, Cell)),
    HandleId(usize),
    SameReferenceId((usize, usize)),
}

/// Undo point for everything a rule check allocates.
struct ExecMark {
    cache_log: usize,
    slots: usize,
    handles: usize,
    store: StoreMark,
    static_applications: usize,
    quantifier_values: usize,
    reference_handles: usize,
    confirmed_rows: usize,
}

/// One row a write through a handle may change: an option of the handle, or a reference row
/// that is a copy of an option's row (equal ids; see `write_targets`).
#[derive(Clone)]
pub(super) struct WriteTarget {
    pub slot: usize,
    /// The handle is this row (the option is chosen and, for a copy, the ids are equal).
    pub chosen: BoolExpr,
    /// Index of the option the target stands for (a copy shares its option's new values).
    pub option: usize,
}

/// Static predicates over integer/id arguments whose truth value never changes during a flow,
/// so equal arguments must give equal results (Ackermann encoding).
#[derive(Clone, Copy, PartialEq, Eq)]
enum StaticFn {
    Relation(usize),
    Group(usize),
    /// Whether row `id` of resource `ridx` matches primary-key value `key` (`delete R by(key)`).
    KeyDelete(usize),
}

struct StaticApplication {
    function: StaticFn,
    args: Vec<LinExpr>,
    holds: BoolExpr,
}

/// First-run snapshot of a `call` to an `idempotent` action, so a duplicate run with identical
/// inputs and unchanged relevant rows preserves the first run's post-call values instead of
/// inventing fresh havoc values.
#[derive(Clone)]
struct CallReplay {
    ran: BoolExpr,
    args: Vec<Val>,
    relevant_types: Vec<usize>,
    slots_after: Vec<(usize, RowValues)>,
}

/// First-run snapshot of a `for` loop, so a duplicate run whose loop inputs and relevant rows
/// have not changed since the first run ended preserves the earlier-iterations havoc before
/// re-running the loop body.
#[derive(Clone)]
struct LoopReplay {
    ran: BoolExpr,
    filters: Vec<Val>,
    relevant_types: Vec<usize>,
    slots_after: Vec<(usize, RowValues)>,
}

pub(super) struct SymExec<'v, 'a> {
    verifier: &'v Verifier<'a>,
    rules: &'v [InvariantRule],
    store: ConstraintStore,
    slots: Vec<RowSlot>,
    handles: Vec<Handle>,
    /// A certain handle per slot, for evaluating rules on it.
    slot_views: HashMap<usize, usize>,
    bindings: Vec<(String, Binding)>,
    /// `guard -> cond` for every `assume` (kept apart so checks can use a prefix of them).
    pub assumptions: Vec<BoolExpr>,
    /// `(slot, guard && handle is slot -> cond on slot's values)` for every `assume` and every
    /// row a handle it reads may be: what the assumption says about that row (`write_steps`).
    focused_assumptions: Vec<(usize, BoolExpr)>,
    /// Collects the handles read while evaluating an `assume` condition.
    handles_read: Option<Vec<usize>>,
    pub cell_writes: Vec<CellWrite>,
    pub state_writes: Vec<StateWrite>,
    pub if_points: Vec<IfPoint>,
    /// Only filled when `check_rules` is set (the invariant check).
    pub rule_checks: Vec<RuleCheck>,
    pub check_rules: bool,
    /// Other flows may run between this flow's transactions (off for duplicate-run checks,
    /// which compare two runs back to back).
    pub model_concurrency: bool,
    /// Resource types the flow writes, creates, upserts or deletes rows of.
    pub mutated_types: Vec<usize>,
    /// A non-linear product was replaced by an unknown value: models may be spurious.
    pub saw_nonlinear: bool,
    /// Some row's reference-following rules were not assumed although its chain of types
    /// would have allowed it (`MAX_DEEP_ASSUMED_ROWS`, or the job ran out of time): a dead
    /// branch or liveness trap that needs them may be missed.
    pub assumptions_cut: bool,
    /// Rows whose reference-following rules were assumed beyond `MAX_ASSUMPTION_DEPTH`.
    deep_assumed_rows: usize,
    /// Deep rows `confirm_finding` may still assume rules on past `MAX_DEEP_ASSUMED_ROWS`.
    confirmation_rows_left: usize,
    /// The rows `confirm_finding` assumed the skipped rules of, in order (undone by
    /// `rollback`).
    confirmed_rows: Vec<(usize, SkippedRules)>,
    /// While a rule check runs (`check_rule_on_once`): the slots it did not bind itself. Their
    /// deferred rules a confirmation needs are not assumed inside the check (a rollback would
    /// drop them, and every later check would bind the same rows again) but listed in
    /// `deferred_rows_needed`, and the check is redone once they are assumed for good.
    slots_before_check: Option<usize>,
    deferred_rows_needed: Vec<usize>,
    type_wide_changes: Vec<TypeWideChange>,
    /// `(type, cell)` the flow's own statements (assignments, creates, deletes) changed on
    /// some row since the last rebase, and the ones only havocs (callees, earlier loop
    /// iterations) changed: a row no flow statement could have broken since the window start
    /// satisfied the rules before every havoc, so it still does (`untouched_by_flow`,
    /// `apply_type_wide_changes`).
    window_writes: Vec<(usize, Cell)>,
    window_havocs: Vec<(usize, Cell)>,
    /// Set while a callee's or loop's effect is applied (`begin_havoc` .. `end_havoc`).
    havocking: bool,
    /// Rules a havoc since the window start was not trusted to keep (`Hypotheses`): rows of
    /// their types may break them now, so no rule of those types is assumed across later
    /// havocs (`untouched_by_flow`).
    window_distrusted: Vec<usize>,
    /// The invariant check's hypotheses; `None` elsewhere (a havoc keeps the row-local rules
    /// of a row that satisfied them, nothing more).
    pub hypotheses: Option<Rc<Hypotheses>>,
    /// `(loop, rule)`: the loop was trusted to keep the rule but its iteration check did not
    /// prove it. The run's other checks are skipped from then on (they assumed the rule
    /// across the loop): the flow is run again without that hypothesis.
    pub loop_breaks_found: Vec<(SrcLoc, usize)>,
    live: BoolExpr,
    pending: PendingChecks,
    /// The flow read or wrote rows since the last rebase (else a rebase changes nothing).
    observed_since_rebase: bool,
    tx_depth: usize,
    /// Environment reads (queries, call results, loop rows) of the first run, replayed by a
    /// duplicate run at the same statements.
    environment: HashMap<EnvKey, Binding>,
    environment_occurrences: HashMap<(usize, usize, usize, &'static str), usize>,
    call_replays: HashMap<EnvKey, CallReplay>,
    loop_replays: HashMap<EnvKey, LoopReplay>,
    replaying: bool,
    /// Set while evaluating flow statements (not rule assumptions or checks).
    tracking_reads: bool,
    /// Rule assumptions are evaluated on `pre` values rather than current ones.
    reading_pre_state: bool,
    /// While evaluating an assignment for one possible row of the target handle, reads through
    /// that handle read that row directly (see `assign`).
    focus: Option<(usize, usize)>,
    /// The types of the rows whose rules are being assumed, outermost first (each assumption
    /// binds the rows its rule reaches, whose rules are assumed in turn).
    assumption_chain: Vec<usize>,
    static_applications: Vec<StaticApplication>,
    /// Quantifiers in flow conditions are unknown but fixed per state: `(key, value)`.
    quantifier_values: Vec<(String, BoolExpr)>,
    /// Per `(type, cell)`, the change counter value when that cell of some row last changed.
    cell_epochs: HashMap<(usize, Cell), u64>,
    change_counter: u64,
    /// Bumped by every rebase: every quantifier may have changed.
    generation: u64,
    /// Per `(handle, cell)`: the option rows' values when the read was defined, and the read
    /// value. Reused while the rows still hold the same values (current or pre-state alike).
    read_cache: HashMap<(usize, Cell), (Vec<Val>, Val)>,
    /// Per pair of reference rows `(earlier, later)`: "their ids are equal", named once (it
    /// guards every value one copies from the other).
    same_reference_ids: HashMap<(usize, usize), BoolExpr>,
    /// Cached values defined since the start, in order, so a rollback can forget the ones whose
    /// defining formulas it drops (see `rollback`).
    cache_log: Vec<CachedDefinition>,
    /// `(type, id, handle)`: the handle a reference value resolves to.
    reference_handles: Vec<(usize, LinExpr, usize)>,
    next_label: Vec<i64>,
    next_stamp: u64,
    /// Per type: whether some statement of the flow (or of a callee) may change its rows.
    /// Rows of the other types keep their pre-state values within a transaction window.
    /// `None` until analysed (see `analyse_changed_types`).
    may_change_type: Option<Vec<bool>>,
    next_step_id: u64,
    /// "The handle is a row of its own", per handle that may alias earlier rows.
    distinct_rows: Vec<BoolExpr>,
    /// Set while executing a duplicate run (`run_again`).
    duplicate_run: Option<DuplicateRun>,
    /// Location of the `query` statement whose row `select_row` is selecting (see there).
    query_stmt_loc: Option<SrcLoc>,
    /// Path guards of the statements enclosing the current one, outermost first: whatever
    /// holds where one of them ran holds where the current statement runs.
    enclosing_guards: Vec<BoolExpr>,
    /// Record the events the run spawns in `spawned`.
    pub record_spawns: bool,
    pub spawned: Vec<SpawnedEvent>,
}

impl<'v, 'a> SymExec<'v, 'a> {
    pub fn new(verifier: &'v Verifier<'a>, rules: &'v [InvariantRule]) -> Self {
        let types = verifier.spec.resources.len();
        Self {
            verifier,
            rules,
            store: ConstraintStore::default(),
            slots: Vec::new(),
            handles: Vec::new(),
            slot_views: HashMap::new(),
            bindings: Vec::new(),
            assumptions: Vec::new(),
            focused_assumptions: Vec::new(),
            handles_read: None,
            cell_writes: Vec::new(),
            state_writes: Vec::new(),
            if_points: Vec::new(),
            rule_checks: Vec::new(),
            check_rules: false,
            model_concurrency: true,
            mutated_types: Vec::new(),
            saw_nonlinear: false,
            assumptions_cut: false,
            deep_assumed_rows: 0,
            confirmation_rows_left: 0,
            confirmed_rows: Vec::new(),
            slots_before_check: None,
            deferred_rows_needed: Vec::new(),
            type_wide_changes: Vec::new(),
            window_writes: Vec::new(),
            window_havocs: Vec::new(),
            havocking: false,
            window_distrusted: Vec::new(),
            hypotheses: None,
            loop_breaks_found: Vec::new(),
            live: BoolExpr::True,
            pending: PendingChecks::default(),
            observed_since_rebase: false,
            tx_depth: 0,
            environment: HashMap::new(),
            environment_occurrences: HashMap::new(),
            call_replays: HashMap::new(),
            loop_replays: HashMap::new(),
            replaying: false,
            tracking_reads: false,
            reading_pre_state: false,
            focus: None,
            assumption_chain: Vec::new(),
            static_applications: Vec::new(),
            quantifier_values: Vec::new(),
            cell_epochs: HashMap::new(),
            change_counter: 0,
            generation: 0,
            read_cache: HashMap::new(),
            same_reference_ids: HashMap::new(),
            cache_log: Vec::new(),
            reference_handles: Vec::new(),
            next_label: vec![0; types],
            next_stamp: 0,
            may_change_type: None,
            next_step_id: 0,
            distinct_rows: Vec::new(),
            duplicate_run: None,
            query_stmt_loc: None,
            enclosing_guards: Vec::new(),
            record_spawns: false,
            spawned: Vec::new(),
        }
    }

    /// Records which types `bodies` (run with `params` bound) may change; see `bind_reference`.
    pub fn analyse_changed_types(&mut self, params: &[ParamDecl], bodies: &[&[Stmt]]) {
        let spec = self.verifier.spec;
        let summaries = self.summaries();
        let outer: Vec<(String, usize)> =
            params.iter().filter_map(|p| Some((p._name.clone(), resource_type(&p.ty)?))).collect();
        let mut may_change = vec![false; spec.resources.len()];
        for body in bodies {
            let effects = effects::loop_body_effects(spec, &summaries, outer.clone(), body);
            for t in effects.type_cells.iter().map(|(t, _)| *t).chain(effects.created_types) {
                may_change[t] = true;
            }
        }
        self.may_change_type = Some(may_change);
    }

    /// Binds the flow parameters and executes its body once (ending with its last commit).
    /// Call `analyse_changed_types` first when a duplicate run will execute other bodies.
    pub fn run(&mut self, flow: &Flow) {
        if self.may_change_type.is_none() {
            self.analyse_changed_types(&flow.params, &[&flow.body]);
        }
        for p in &flow.params {
            let binding = match resource_type(&p.ty) {
                Some(ridx) => Binding::Row(self.bind_existing_row(ridx, &p._name, true, &BoolExpr::True)),
                None => Binding::Scalar(self.fresh_value(&p.ty)),
            };
            self.bindings.push((p._name.clone(), binding));
        }
        if let Some((pname, handled)) = &flow.entry_state {
            if let Some(Val::Int(st)) = self.lookup_row(pname).and_then(|h| self.read_cell(h, Cell::State)) {
                let entry_states = self.verifier.handler_entry_states(&flow.subject, *handled);
                let in_entry_state =
                    entry_states.iter().map(|&s| BoolExpr::eq_lin(&st, &LinExpr::constant(s as i64))).collect();
                self.assumptions.push(BoolExpr::or(in_entry_state));
            }
        }
        self.start_run(false);
        self.exec_flow_body(|ex| ex.exec_block(&flow.body, &BoolExpr::True));
        self.commit(&BoolExpr::True, end_loc(&flow.body));
    }

    /// Executes the flow a second time on the resulting state (a duplicate delivery),
    /// re-reading the same call results and loop rows at the same statements; queries select
    /// again. An event redelivery runs the handler for the state the first run left
    /// (`dispatch`). The second run may stop at any `assume` that fails: what it committed by
    /// then stays (see `committed_values`).
    pub fn run_again(&mut self, flow: &Flow, dispatch: Option<&EventDispatch>) {
        self.start_run(true);
        self.duplicate_run =
            Some(DuplicateRun { stopped: BoolExpr::False, committed: self.slots.iter().map(|s| s.cur.clone()).collect() });
        let primary = dispatch.and_then(|d| self.lookup_row(&d.primary).map(|h| (d, h)));
        match primary {
            Some((dispatch, handle)) => {
                let Some(Val::Int(state)) = self.read_cell(handle, Cell::State) else { return };
                let arms = dispatch
                    .handlers
                    .iter()
                    .map(|(s, _)| BoolExpr::eq_lin(&state, &LinExpr::constant(*s as i64)))
                    .collect();
                self.exec_flow_body(|ex| {
                    ex.exec_arms(&BoolExpr::True, arms, false, &mut |ex, arm, guard| {
                        ex.exec_block(&dispatch.handlers[arm].1, guard)
                    })
                });
            }
            None => self.exec_flow_body(|ex| ex.exec_block(&flow.body, &BoolExpr::True)),
        }
        self.commit(&BoolExpr::True, end_loc(&flow.body));
    }

    /// The row's values as the duplicate run left them: from its last commit point before an
    /// `assume` failed (or the end of the flow).
    pub fn committed_values(&self, slot: usize) -> RowValues {
        match self.duplicate_run.as_ref().and_then(|run| run.committed.get(slot)) {
            Some(values) => values.clone(),
            None => self.slot_values_before_run(slot),
        }
    }

    /// The row's values when the run that first bound it started: after the first run for
    /// rows the duplicate run binds first.
    pub fn slot_values_before_run(&self, slot: usize) -> RowValues {
        self.slots[slot].initial.0.clone()
    }

    /// Delivers an event the first run spawned (see `spawned`): the handler for the state its
    /// primary row is in, where the spawn happened.
    ///
    /// Like the duplicate run, the delivery stops where an `assume` fails or a query finds no
    /// row: what it committed before stays, its later writes do not happen on that path.
    pub fn run_spawned(&mut self, spawn: &SpawnedEvent, params: &[ParamDecl], dispatch: &EventDispatch) {
        self.start_run(false);
        let outer_run = self.duplicate_run.replace(DuplicateRun {
            stopped: BoolExpr::False,
            committed: self.slots.iter().map(|s| s.cur.clone()).collect(),
        });
        let outer_bindings = self.bindings.len();
        for (idx, p) in params.iter().enumerate() {
            let binding = match (resource_type(&p.ty), spawn.args.get(idx)) {
                // A reference passed as the row argument.
                (Some(ridx), Some(Binding::Scalar(Val::Int(id)))) => {
                    Binding::Row(self.bind_reference(ridx, id.clone()))
                }
                (_, Some(binding)) => binding.clone(),
                // A header `spawns X` passes no arguments: the event may be about any row.
                (Some(ridx), None) => Binding::Row(self.bind_existing_row(ridx, &p._name, true, &spawn.guard)),
                (None, None) => Binding::Scalar(self.fresh_value(&p.ty)),
            };
            self.bindings.push((p._name.clone(), binding));
        }
        if let Some(Val::Int(state)) = self.lookup_row(&dispatch.primary).and_then(|h| self.read_cell(h, Cell::State)) {
            let arms = dispatch.handlers.iter().map(|(s, _)| BoolExpr::eq_lin(&state, &LinExpr::constant(*s as i64))).collect();
            self.tracking_reads = true;
            self.exec_arms(&spawn.guard, arms, false, &mut |ex, arm, guard| ex.exec_block(&dispatch.handlers[arm].1, guard));
            self.tracking_reads = false;
            let end = dispatch.handlers.iter().find_map(|(_, body)| body.last()).map(|st| st.loc);
            self.commit(&spawn.guard, end.unwrap_or(SrcLoc { line: 0, col: 0, file: 0 }));
        }
        self.bindings.truncate(outer_bindings);
        // The delivery's result is what it committed before it stopped.
        let committed: Vec<RowValues> = (0..self.slots.len()).map(|slot| self.committed_values(slot)).collect();
        for (slot, values) in committed.into_iter().enumerate() {
            self.slots[slot].cur = values;
        }
        self.duplicate_run = outer_run;
    }

    fn start_run(&mut self, replaying: bool) {
        self.replaying = replaying;
        self.environment_occurrences.clear();
        self.live = BoolExpr::True;
        self.tx_depth = 0;
    }

    fn exec_flow_body(&mut self, exec: impl FnOnce(&mut Self)) {
        let params_len = self.bindings.len();
        self.tracking_reads = true;
        exec(self);
        self.tracking_reads = false;
        self.bindings.truncate(params_len);
    }

    /// Is `assume`s `[..assumptions_len]` and `goals` satisfiable? For questions whose
    /// UNSAT answer is a finding (a dead branch, a missing transition): a model is confirmed
    /// under the skipped rules of the rows it involves (`confirm_finding`), so a row the flow
    /// does not read cannot make an arm look reachable; one that needs more rows than that
    /// binds stays SAT (the checks err towards reachable).
    pub fn query(&mut self, assumptions_len: usize, goals: &[BoolExpr]) -> SatResult {
        let answer = self.store.query(&self.assumptions[..assumptions_len], goals);
        // Cut rows are left out: a run with cut rows says its dead branch and liveness results
        // are incomplete anyway, and confirming every reachable arm under them would bind up
        // to `MAX_CONFIRMATION_ROWS` rows per arm.
        match self.confirm_answer(assumptions_len, goals, &[], answer.clone(), false) {
            (SatResult::Unknown, true) => answer,
            (confirmed, _) => confirmed,
        }
    }

    /// `query`, with a model that also gives `shown` the values they have (for findings).
    pub fn query_mentioning(&self, assumptions_len: usize, goals: &[BoolExpr], shown: &[&Val]) -> SatResult {
        self.store.query_mentioning(&self.assumptions[..assumptions_len], goals, shown)
    }

    /// `query_mentioning` for a question whose SAT answer is reported as a finding: the model
    /// is confirmed under the rules of the rows it involves (`confirm_finding`). The flag:
    /// `Unknown` because confirming it needed too many rows.
    pub fn query_finding(&mut self, assumptions_len: usize, goals: &[BoolExpr], shown: &[&Val]) -> (SatResult, bool) {
        let answer = self.query_mentioning(assumptions_len, goals, shown);
        self.confirm_finding(assumptions_len, goals, shown, answer)
    }

    pub fn slot_count(&self) -> usize {
        self.slots.len()
    }

    pub fn slot_values(&self, slot: usize) -> &RowValues {
        &self.slots[slot].cur
    }

    pub fn slot_pre_values(&self, slot: usize) -> &RowValues {
        &self.slots[slot].pre
    }

    pub fn slot_name(&self, slot: usize) -> &str {
        &self.slots[slot].name
    }

    pub fn slot_type(&self, slot: usize) -> usize {
        self.slots[slot].ridx
    }

    pub fn slot_created(&self, slot: usize) -> bool {
        self.slots[slot].created
    }

    /* ---- Statements ---- */

    fn exec_block(&mut self, stmts: &[Stmt], guard: &BoolExpr) {
        for st in stmts {
            // After a `return` the rest of the block never runs.
            if matches!(self.live, BoolExpr::False) {
                break;
            }
            self.exec_stmt(st, guard);
        }
    }

    /// The condition under which the statement runs: the enclosing arms' conditions and "no
    /// `return` happened yet".
    fn path_guard(&mut self, guard: &BoolExpr) -> BoolExpr {
        if matches!(self.live, BoolExpr::True) {
            return guard.clone();
        }
        let both = BoolExpr::and(vec![guard.clone(), self.live.clone()]);
        self.store.named(both)
    }

    fn exec_stmt(&mut self, st: &Stmt, guard: &BoolExpr) {
        let guard = self.path_guard(guard);
        self.enclosing_guards.push(guard.clone());
        self.exec_stmt_under(st, &guard);
        self.enclosing_guards.pop();
    }

    fn exec_stmt_under(&mut self, st: &Stmt, guard: &BoolExpr) {
        match &st.kind {
            StmtKind::Assume { cond } if self.duplicate_run.is_some() => {
                let holds = self.eval(cond).into_bool();
                self.continue_only_where(guard, holds);
            }
            StmtKind::Assume { cond } => {
                self.handles_read = Some(Vec::new());
                let holds = self.eval(cond).into_bool();
                let handles = self.handles_read.take().unwrap_or_default();
                self.continue_only_where(guard, holds);
                if self.check_rules {
                    self.focus_assumption(cond, guard, &handles);
                }
            }
            StmtKind::Assign { target_name, field_name, value } => {
                // Sema guarantees assignment targets are resource variables, which are always bound.
                let Some(handle) = self.lookup_row(target_name) else { return };
                let Some(cell) = field_cell_of(self.verifier.spec, self.handles[handle].ridx, field_name) else { return };
                if cell == Cell::State {
                    self.record_state_write(handle, value, guard);
                }
                self.assign(handle, cell, value, guard, st.loc);
            }
            StmtKind::Create { var_name, res_name, fields } => {
                let Some(ridx) = self.resource_idx(res_name) else { return };
                let name = var_name.clone().unwrap_or_else(|| format!("new {}", res_name));
                let slot = self.new_slot(ridx, &name, SlotKind::Created);
                let handle = self.certain_handle(slot);
                self.write_each(handle, Cell::Alive, |_, _| Val::Bool(BoolExpr::True), guard, st.loc);
                self.apply_initializers(handle, fields, guard, st.loc);
                self.bind_optional(var_name, Binding::Row(handle));
            }
            StmtKind::Upsert { var_name, res_name, fields } => {
                let Some(ridx) = self.resource_idx(res_name) else { return };
                let name = var_name.clone().unwrap_or_else(|| format!("upserted {}", res_name));
                let Binding::Row(handle) =
                    self.environment(st.loc, "upsert", |ex| Binding::Row(ex.bind_existing_row(ridx, &name, false, guard)))
                else {
                    return;
                };
                self.upsert(handle, fields, guard, st.loc);
                self.bind_optional(var_name, Binding::Row(handle));
            }
            StmtKind::Delete { target_name, by_key: None } => {
                if let Some(handle) = self.lookup_row(target_name) {
                    self.write_each(handle, Cell::Alive, |_, _| Val::Bool(BoolExpr::False), guard, st.loc);
                }
            }
            StmtKind::Delete { target_name, by_key: Some(key_expr) } => {
                if let Some(ridx) = self.resource_idx(target_name) {
                    self.delete_some_rows(ridx, key_expr, guard, st.loc);
                }
            }
            StmtKind::Query { var_name, res_name, filter_cols, filter_values } => {
                let (Some(v), Some(ridx)) = (var_name, self.resource_idx(res_name)) else { return };
                let filters = self.query_filters(ridx, filter_cols, filter_values);
                self.query_stmt_loc = Some(st.loc);
                let binding = if self.replaying {
                    // A duplicate run selects again: the first run may have changed which rows
                    // match (`claim the next free job` claims another one).
                    Binding::Row(self.select_row(ridx, v, true, &filters, guard))
                } else {
                    self.environment(st.loc, "query", |ex| Binding::Row(ex.select_row(ridx, v, true, &filters, guard)))
                };
                self.query_stmt_loc = None;
                self.bindings.push((v.clone(), binding));
            }
            StmtKind::Call { callee, args, .. } => self.apply_call_effects(callee, args, guard, st.loc),
            StmtKind::LetCall { var_name, callee, args, .. } => {
                self.apply_call_effects(callee, args, guard, st.loc);
                let return_type = self.call_return_type(callee);
                let binding = self.environment(st.loc, "call result", |ex| match resource_type(&return_type) {
                    Some(ridx) => Binding::Row(ex.bind_existing_row(ridx, var_name, true, guard)),
                    None => Binding::Scalar(ex.fresh_value(&return_type)),
                });
                self.bindings.push((var_name.clone(), binding));
            }
            // Spawned events run later, in their own flows.
            // Spawned events run later, in their own flows; the idempotency check runs the
            // first run's spawns before the duplicate (`run_spawned`).
            StmtKind::Spawn { event_name, args, .. } => {
                if self.record_spawns {
                    let args = args
                        .iter()
                        .map(|arg| match &arg.kind {
                            ExprKind::Ident { name, .. } if self.lookup_row(name).is_some() => self.lookup(name).cloned(),
                            _ => Some(Binding::Scalar(self.eval(arg))),
                        })
                        .collect::<Option<Vec<_>>>();
                    if let Some(args) = args {
                        self.spawned.push(SpawnedEvent { event: event_name.clone(), args, guard: guard.clone() });
                    }
                }
            }
            StmtKind::Return { .. } => {
                if self.tx_depth == 0 {
                    self.commit_returned_path(guard, st.loc);
                }
                self.live = BoolExpr::False;
            }
            StmtKind::If { cond, then_body, else_body } => {
                let holds = self.eval(cond).into_bool();
                self.if_points.push(IfPoint {
                    loc: cond.loc,
                    guard: guard.clone(),
                    cond: holds.clone(),
                    assumptions_len: self.assumptions.len(),
                    then_empty: then_body.is_empty(),
                    else_empty: else_body.is_empty(),
                });
                // An empty arm is the implicit fall-through of `exec_arms`.
                let mut arms = Vec::new();
                let mut bodies = Vec::new();
                if !then_body.is_empty() {
                    arms.push(holds.clone());
                    bodies.push(then_body);
                }
                if !else_body.is_empty() {
                    arms.push(BoolExpr::not(holds));
                    bodies.push(else_body);
                }
                let exhaustive = arms.len() == 2;
                self.exec_arms(guard, arms, exhaustive, &mut |ex, arm, arm_guard| ex.exec_block(bodies[arm], arm_guard));
            }
            StmtKind::Tx { body, .. } => {
                let top_level = self.tx_depth == 0;
                if top_level {
                    self.begin_transaction(guard, st.loc);
                }
                self.tx_depth += 1;
                self.exec_block(body, guard);
                self.tx_depth -= 1;
                if top_level {
                    self.commit(guard, st.loc);
                }
            }
            StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } => {
                let Some(ridx) = self.resource_idx(res_name) else { return };
                self.exec_loop(st.loc, var_name, ridx, (filter_cols, filter_values), body, guard);
            }
        }
    }

    /// The flow goes on past this statement (reached under `guard`) only where `holds`: a
    /// failed `assume`, or a query that finds no row, ends it there (its earlier commits stay).
    /// An assumption, so checks of earlier points (`assumptions_len`) do not see it; in a
    /// duplicate run, it stops the run instead.
    fn continue_only_where(&mut self, guard: &BoolExpr, holds: BoolExpr) {
        let Some(run) = &self.duplicate_run else {
            self.assumptions.push(BoolExpr::implies(guard.clone(), holds));
            return;
        };
        let fails_here = BoolExpr::and(vec![guard.clone(), BoolExpr::not(holds)]);
        let stopped = self.store.named(BoolExpr::or(vec![run.stopped.clone(), fails_here]));
        if let Some(run) = &mut self.duplicate_run {
            run.stopped = stopped;
        }
    }

    fn record_state_write(&mut self, handle: usize, value: &Expr, guard: &BoolExpr) {
        let Some(Val::Int(before)) = self.read_cell(handle, Cell::State) else { return };
        let after = self.eval(value).into_int();
        let ridx = self.handles[handle].ridx;
        self.state_writes.push(StateWrite { ridx, guard: guard.clone(), before, after, assumptions_len: None });
    }

    /// Runs mutually exclusive arms (`conds`) from the same state and merges their results:
    /// each changed cell becomes `cond_1 ? arm_1 : cond_2 ? arm_2 : ... : before`. With
    /// `exhaustive` one of the arms always runs, so the last arm replaces `before`.
    fn exec_arms(
        &mut self,
        guard: &BoolExpr,
        conds: Vec<BoolExpr>,
        exhaustive: bool,
        run_arm: &mut dyn FnMut(&mut Self, usize, &BoolExpr),
    ) {
        if conds.is_empty() {
            return;
        }
        let live_before = std::mem::replace(&mut self.live, BoolExpr::True);
        let before = self.save_branch_state();
        let mut ends = Vec::new();
        for (arm, cond) in conds.iter().enumerate() {
            self.restore_branch_state(&before);
            self.live = BoolExpr::True;
            let arm_guard = self.store.named(BoolExpr::and(vec![guard.clone(), cond.clone()]));
            let saved_bindings = self.bindings.len();
            run_arm(self, arm, &arm_guard);
            self.bindings.truncate(saved_bindings);
            ends.push(self.save_branch_state());
        }
        // An arm's values only apply where the path had not returned before the statement.
        let live_matters = !matches!(live_before, BoolExpr::True);
        let merge_conds: Vec<BoolExpr> = conds
            .iter()
            .map(|c| if live_matters { BoolExpr::and(vec![live_before.clone(), c.clone()]) } else { c.clone() })
            .collect();
        let mut merged = if exhaustive && !live_matters {
            ends.pop().expect("at least one arm")
        } else {
            BranchState { live: BoolExpr::True, ..before }
        };
        for (cond, end) in merge_conds.iter().zip(ends).rev() {
            let cond = self.store.named(cond.clone());
            merged = self.merge_branch_states(&cond, end, merged);
        }
        self.restore_branch_state(&merged);
        let live = BoolExpr::and(vec![live_before, merged.live]);
        self.live = self.store.named(live);
    }

    fn save_branch_state(&self) -> BranchState {
        BranchState {
            cells: self.slots.iter().map(|s| (s.cur.clone(), s.stamp)).collect(),
            live: self.live.clone(),
            pending: self.pending.clone(),
            observed: self.observed_since_rebase,
        }
    }

    fn restore_branch_state(&mut self, state: &BranchState) {
        let cells = self.complete_branch_cells(&state.cells);
        for (slot, (values, stamp)) in self.slots.iter_mut().zip(cells) {
            slot.cur = values;
            slot.stamp = stamp;
        }
        self.live = state.live.clone();
        self.pending = state.pending.clone();
        self.observed_since_rebase = state.observed;
    }

    /// `cond ? then_state : else_state`, cell by cell (unchanged slots share their stamp).
    fn merge_branch_states(&mut self, cond: &BoolExpr, then_state: BranchState, else_state: BranchState) -> BranchState {
        let mut cells = Vec::with_capacity(self.slots.len());
        let then_cells = self.complete_branch_cells(&then_state.cells);
        let else_cells = self.complete_branch_cells(&else_state.cells);
        for ((then_values, then_stamp), (else_values, else_stamp)) in then_cells.into_iter().zip(else_cells) {
            if then_stamp == else_stamp {
                cells.push((then_values, then_stamp));
                continue;
            }
            let mut merged = else_values.clone();
            for cell in then_values.cells() {
                let (Some(a), Some(b)) = (then_values.get(cell), else_values.get(cell)) else { continue };
                if !same_val(&a, &b) {
                    merged.set(cell, self.store.ite(cond, a, b));
                }
            }
            cells.push((merged, self.new_stamp()));
        }
        let live = self
            .store
            .ite(cond, Val::Bool(then_state.live), Val::Bool(else_state.live))
            .into_bool();
        let mut pending = then_state.pending;
        pending.union(&else_state.pending);
        BranchState { cells, live, pending, observed: then_state.observed || else_state.observed }
    }

    /// Before a top-level transaction: writes made outside any transaction are committed, and
    /// if the flow has looked at the database, other flows may have changed it since.
    fn begin_transaction(&mut self, guard: &BoolExpr, loc: SrcLoc) {
        if self.model_concurrency && self.observed_since_rebase {
            self.commit(guard, loc);
            self.rebase();
        } else if self.duplicate_run.is_some() {
            // Writes made outside any transaction are committed by now.
            self.record_duplicate_commit(guard);
        }
    }

    /// A commit point: the rows changed since the last one must satisfy the rules now, under
    /// the assumptions made so far, and pending state transitions become observable.
    fn commit(&mut self, guard: &BoolExpr, loc: SrcLoc) {
        let committed = self.assumptions.len();
        for w in self.state_writes.iter_mut().filter(|w| w.assumptions_len.is_none()) {
            w.assumptions_len = Some(committed);
        }
        if self.check_rules {
            self.check_pending_rules(Checkpoint::Commit, guard, loc);
        }
        self.record_duplicate_commit(guard);
        self.pending = PendingChecks::default();
    }

    /// A `return` outside any transaction ends the flow on this path: its writes are final
    /// now. Checked here, because a later top-level `tx` only commits the paths that reach it
    /// and then reads fresh values for every row. (Pending state transitions stay pending:
    /// later `assume`s do not apply to a returned path anyway.)
    fn commit_returned_path(&mut self, guard: &BoolExpr, loc: SrcLoc) {
        if self.check_rules {
            self.check_pending_rules(Checkpoint::Commit, guard, loc);
        }
        self.record_duplicate_commit(guard);
        self.pending = PendingChecks::default();
    }

    /// In a duplicate run, the current values become the committed ones where the commit is
    /// reached (`guard`) and no `assume` stopped the run before it.
    fn record_duplicate_commit(&mut self, guard: &BoolExpr) {
        let Some(run) = &self.duplicate_run else { return };
        let reached = BoolExpr::and(vec![guard.clone(), BoolExpr::not(run.stopped.clone())]);
        let reached = self.store.named(reached);
        for idx in 0..self.slots.len() {
            let before = self.committed_values(idx);
            let now = self.slots[idx].cur.clone();
            let mut merged = before.clone();
            for cell in now.cells() {
                let (Some(a), Some(b)) = (now.get(cell), before.get(cell)) else { continue };
                if !same_val(&a, &b) {
                    merged.set(cell, self.store.ite(&reached, a, b));
                }
            }
            let Some(run) = &mut self.duplicate_run else { return };
            if idx < run.committed.len() {
                run.committed[idx] = merged;
            } else {
                run.committed.push(merged);
            }
        }
    }

    /// Another flow may have run: every row now holds some values satisfying the rules
    /// (rows keep their identity and existence). The flow's own writes were checked at the
    /// commit just before. Unconditional even inside an `if` arm: other flows run whichever arm
    /// this flow takes (the other arms then just keep the older values they read).
    fn rebase(&mut self) {
        for idx in 0..self.slots.len() {
            let mut values = self.fresh_values(self.slots[idx].ridx);
            values.alive = self.slots[idx].cur.alive.clone();
            self.slots[idx].pre = values;
        }
        for idx in 0..self.slots.len() {
            let stamp = self.new_stamp();
            let slot = &mut self.slots[idx];
            slot.cur = slot.pre.clone();
            slot.stamp = stamp;
            slot.handle_written.clear();
            slot.flow_written.clear();
            slot.may_break_rules = false;
        }
        // Copies of one row got the same new values.
        for idx in 0..self.slots.len() {
            let cells = self.slots[idx].pre.cells();
            self.link_to_earlier_copies(idx, &cells, true);
        }
        // The rows the flow bound first, then the rows rules bound while the rebase has bound
        // few new rows: re-assuming the rules of every row binds new rows for each reference
        // every time, whose rules bind more (42 rows became 249 at one rebase). The others'
        // rules are deferred (`defer_reference_rules`).
        let existing = self.slots.len();
        let (by_rules, by_flow): (Vec<usize>, Vec<usize>) = (0..existing).partition(|&i| self.slots[i].bound_by_rules);
        for idx in by_flow {
            self.assume_rules_on_pre(idx);
        }
        for idx in by_rules {
            if self.slots.len() - existing >= MAX_REBASE_BOUND_ROWS {
                self.defer_reference_rules(idx);
            } else {
                self.assume_rules_on_pre(idx);
            }
        }
        // Rows not bound yet are arbitrary valid rows again.
        self.type_wide_changes.clear();
        self.window_writes.clear();
        self.window_havocs.clear();
        self.window_distrusted.clear();
        self.generation += 1;
        self.observed_since_rebase = false;
    }

    /// `for v in query R { body }` runs the body once per matching row, any number of times.
    /// Encoded inductively: the cells the body writes are havocked to "the values after some
    /// earlier iterations", then one iteration runs on some row. A havocked row is assumed to
    /// satisfy the row-local rules only if it did at loop entry, and the invariant check proves
    /// that one iteration from such a state preserves every rule (the inductive step), so the
    /// post-loop state over-approximates every iteration count.
    fn exec_loop(
        &mut self,
        loc: SrcLoc,
        var_name: &str,
        ridx: usize,
        (filter_cols, filter_values): (&[String], &[Option<Expr>]),
        body: &[Stmt],
        guard: &BoolExpr,
    ) {
        let Binding::Scalar(Val::Bool(loop_runs)) =
            self.environment(loc, "loop runs", |ex| Binding::Scalar(Val::Bool(ex.store.fresh_bool())))
        else {
            return;
        };
        let effects = self.loop_effects(var_name, ridx, body);
        let relevant_types = if !self.model_concurrency {
            self.loop_relevant_types(ridx, filter_values, body, &effects)
        } else {
            Vec::new()
        };
        self.exec_arms(guard, vec![loop_runs], false, &mut |ex, _, body_guard| {
            let loop_key = (!ex.model_concurrency).then(|| ex.next_env_key(loc, "loop_replay"));
            let filter_vals: Vec<Val> = if loop_key.is_some() {
                filter_values.iter().flatten().map(|e| ex.eval(e)).collect()
            } else {
                Vec::new()
            };
            let replay_unchanged = if ex.replaying {
                loop_key.and_then(|k| ex.loop_replays.get(&k).cloned()).map(|replay| {
                    let mut conds = vec![replay.ran];
                    conds.extend(replay.filters.iter().zip(&filter_vals).map(|(a, b)| val_equal(a, b)));
                    conds.push(ex.slots_unchanged_since(&replay.relevant_types, &replay.slots_after));
                    ex.store.named(BoolExpr::and(conds))
                })
            } else {
                None
            };
            let before_havoc: Vec<RowValues> = if replay_unchanged.is_some() {
                ex.slots.iter().map(|s| s.cur.clone()).collect()
            } else {
                Vec::new()
            };
            let mut changed = effects.type_cells.clone();
            changed.extend(effects.created_types.iter().map(|&t| (t, Cell::Alive)));
            let trust = ex.havoc_trust(None, Some(loc));
            let held = ex.begin_havoc(changed, trust.clone());
            ex.havoc_type_cells(&effects.type_cells, body_guard, Some(loc));
            for &t in &effects.created_types {
                ex.note_type_changed(t, Cell::Alive);
            }
            ex.end_havoc(held);
            if let Some(unchanged) = &replay_unchanged {
                for (slot, before_row) in before_havoc.iter().enumerate() {
                    let same = row_values_equal(&ex.slots[slot].cur, before_row);
                    ex.store.constrain(BoolExpr::implies(unchanged.clone(), same));
                }
            }
            let outer_pending = std::mem::take(&mut ex.pending);
            let filters = ex.query_filters(ridx, filter_cols, filter_values);
            let row = ex.environment(loc, "loop row", |ex| Binding::Row(ex.select_row(ridx, var_name, true, &filters, body_guard)));
            ex.bindings.push((var_name.to_string(), row));
            ex.exec_block(body, body_guard);
            if !ex.replaying && ex.duplicate_run.is_none() {
                if let Some(key) = loop_key {
                    let slots_after = ex.snapshot_relevant_slots(&relevant_types);
                    ex.loop_replays.insert(
                        key,
                        LoopReplay {
                            ran: body_guard.clone(),
                            filters: filter_vals,
                            relevant_types: relevant_types.clone(),
                            slots_after,
                        },
                    );
                }
            }
            if ex.check_rules {
                // Checked now, with the assumptions so far: a later `assume` cannot undo an
                // iteration that already left a row invalid for the next one.
                let checks_before = ex.rule_checks.len();
                ex.check_pending_rules(Checkpoint::LoopIteration, body_guard, loc);
                if let Some(trust) = &trust {
                    for check in &ex.rule_checks[checks_before..] {
                        let key = (loc, check.rule);
                        let proven = matches!(check.result, SatResult::Unsat);
                        if !proven && trust[check.rule] && !ex.rules[check.rule].row_local && !ex.loop_breaks_found.contains(&key) {
                            ex.loop_breaks_found.push(key);
                        }
                    }
                }
            }
            ex.pending.union(&outer_pending);
        });
    }

    fn loop_effects(&mut self, var_name: &str, ridx: usize, body: &[Stmt]) -> BodyEffects {
        let mut outer: Vec<(String, usize)> = self
            .bindings
            .iter()
            .filter_map(|(name, b)| match b {
                Binding::Row(h) => Some((name.clone(), self.handles[*h].ridx)),
                Binding::Scalar(_) => None,
            })
            .collect();
        outer.push((var_name.to_string(), ridx));
        let summaries = self.summaries();
        effects::loop_body_effects(self.verifier.spec, &summaries, outer, body)
    }

    /// The call summaries, computed once per verification (every flow of every check uses them).
    fn summaries(&mut self) -> Rc<Vec<BodyEffects>> {
        let spec = self.verifier.spec;
        let flows = &self.verifier.summary;
        Rc::clone(self.verifier.call_effects.get_or_init(|| Rc::new(effects::action_summaries(spec, flows))))
    }

    /// A `call`: the callee is verified on its own (it preserves the rules from any valid
    /// state), so here only its effect matters: the cells it may write become unknown, on the
    /// argument rows for cells written through its parameters and on every row of a type for
    /// rows it finds itself. A row satisfying every rule before the call still does after it
    /// (`begin_havoc`).
    fn apply_call_effects(&mut self, callee: &str, args: &[Expr], guard: &BoolExpr, loc: SrcLoc) {
        let spec = self.verifier.spec;
        let Some(cidx) = spec.actions.iter().position(|a| a.name == callee) else { return };
        let summary = self.summaries()[cidx].clone();
        let params = &spec.actions[cidx].params;
        let track_idempotent_call = !self.model_concurrency && spec.actions[cidx].idempotent;
        let call_key = track_idempotent_call.then(|| self.next_env_key(loc, "call_replay"));
        let arg_vals: Vec<Val> = if track_idempotent_call {
            args.iter().map(|a| self.eval(a)).collect()
        } else {
            Vec::new()
        };
        let relevant_types = if track_idempotent_call && !self.replaying && self.duplicate_run.is_none() {
            self.callee_relevant_types(cidx, &summary)
        } else {
            Vec::new()
        };
        let replay_no_op = if self.replaying {
            call_key.and_then(|k| self.call_replays.get(&k).cloned()).and_then(|replay| {
                if let Some(key_name) = &spec.actions[cidx].idempotency_key {
                    let key_idx = params.iter().position(|p| p._name == *key_name)?;
                    let (v1, v2) = (replay.args.get(key_idx)?, arg_vals.get(key_idx)?);
                    Some(self.store.named(BoolExpr::and(vec![replay.ran, val_equal(v1, v2)])))
                } else if arg_vals.len() == params.len() && replay.args.len() == arg_vals.len() {
                    let mut conds = vec![replay.ran];
                    conds.extend(replay.args.iter().zip(&arg_vals).map(|(a, b)| val_equal(a, b)));
                    conds.push(self.slots_unchanged_since(&replay.relevant_types, &replay.slots_after));
                    Some(self.store.named(BoolExpr::and(conds)))
                } else {
                    None
                }
            })
        } else {
            None
        };
        let mut type_cells = summary.type_cells.clone();
        let mut handle_cells = Vec::new();
        for p in dedup(summary.param_cells.iter().map(|(p, _)| *p)) {
            let cells: Vec<Cell> = summary.param_cells.iter().filter(|(q, _)| *q == p).map(|(_, c)| *c).collect();
            let Some(ptype) = resource_type(&params[p].ty) else { continue };
            let handle = match args.get(p) {
                Some(arg) => match &arg.kind {
                    ExprKind::Ident { name, .. } if self.lookup_row(name).is_some() => self.lookup_row(name),
                    _ => {
                        let id = self.eval(arg).into_int();
                        Some(self.bind_reference(ptype, id))
                    }
                },
                None => None,
            };
            match handle {
                Some(h) => handle_cells.push((h, cells)),
                None => type_cells.extend(cells.into_iter().map(|c| (ptype, c))),
            }
        }
        let before_havoc: Vec<RowValues> = if replay_no_op.is_some() {
            self.slots.iter().map(|s| s.cur.clone()).collect()
        } else {
            Vec::new()
        };
        let mut changed = type_cells.clone();
        for (h, cells) in &handle_cells {
            let ridx = self.handles[*h].ridx;
            changed.extend(cells.iter().map(|&c| (ridx, c)));
        }
        changed.extend(summary.created_types.iter().map(|&t| (t, Cell::Alive)));
        let trust = self.havoc_trust(Some(callee), None);
        let held = self.begin_havoc(changed, trust);
        for (h, cells) in handle_cells {
            self.havoc_handle_cells(h, &cells, guard, loc);
        }
        self.havoc_type_cells(&type_cells, guard, Some(loc));
        self.end_havoc(held);
        if let Some(no_op) = &replay_no_op {
            for (slot, before_row) in before_havoc.iter().enumerate() {
                let same = row_values_equal(&self.slots[slot].cur, before_row);
                self.store.constrain(BoolExpr::implies(no_op.clone(), same));
            }
        }
        self.havocking = true;
        for &t in &summary.created_types {
            let created_slot = self.bind_call_created_row(t, callee, loc);
            if let Some(no_op) = &replay_no_op {
                let not_created = BoolExpr::not(self.slots[created_slot].cur.alive.clone());
                self.store.constrain(BoolExpr::implies(no_op.clone(), not_created));
            }
        }
        self.havocking = false;
        if !self.replaying && self.duplicate_run.is_none() {
            if let Some(key) = call_key {
                let slots_after = self.snapshot_relevant_slots(&relevant_types);
                self.call_replays.insert(
                    key,
                    CallReplay { ran: guard.clone(), args: arg_vals, relevant_types, slots_after },
                );
            }
        }
    }

    /// Per rule: may a callee's (or a loop's earlier iterations') changes be assumed to keep
    /// it on a row that satisfied every rule before? Only in the invariant check
    /// (`hypotheses`), and only for a callee proven to preserve it (`preserved_by_action`) or
    /// a loop whose iteration check did not find it broken (that check is the inductive step,
    /// so within its own flow the loop is trusted until it fails). `None`: only the row-local
    /// rules, of a row that satisfied them before.
    fn havoc_trust(&self, callee: Option<&str>, loop_loc: Option<SrcLoc>) -> Option<Vec<bool>> {
        let hypotheses = self.hypotheses.as_ref()?;
        let rules = self.rules.len();
        Some(match (callee, loop_loc) {
            (Some(name), _) => hypotheses.preserved_by_action.get(name).cloned().unwrap_or_else(|| vec![false; rules]),
            (None, Some(loc)) => (0..rules).map(|r| !hypotheses.loop_breaks.contains(&(loc, r))).collect(),
            (None, None) => vec![false; rules],
        })
    }

    /// Before a callee's or earlier loop iterations' writes to `cells` (`(type, cell)`), for
    /// each bound row whose rules read one of them. The callee (or loop body) is checked on its
    /// own to preserve the rules from any valid state, so a row satisfying every rule before
    /// still satisfies the ones it is trusted to keep (`havoc_trust`) afterwards; a row the
    /// flow already broke a rule on may come back breaking any of them. A row no statement of
    /// the flow could have broken since the window start (`untouched_by_flow`) is valid now,
    /// so `end_havoc` just assumes those rules afterwards. For the others it assumes the
    /// row-local rules where they held before, as for rows whose reference-following rules
    /// were not assumed on their pre-state (bound only by rule assumptions, deferred or cut)
    /// and rows the flow created. All of one callee's changes are applied in between: a row
    /// is only assumed valid in states that exist.
    fn begin_havoc(&mut self, cells: Vec<(usize, Cell)>, trust: Option<Vec<bool>>) -> HavocStart {
        self.havocking = true;
        let rules = self.rules;
        let mut held = Vec::new();
        for slot in 0..self.slots.len() {
            let s = &self.slots[slot];
            let ridx = s.ridx;
            let full = trust.is_some() && s.pre_fully_assumed && !s.created && !s.bound_by_rules && self.untouched_by_flow(slot);
            let affected = rules
                .iter()
                .any(|r| r.ridx == ridx && (r.row_local || full) && cells.iter().any(|&(t, c)| r.reads(t, c)));
            if !affected {
                continue;
            }
            if full {
                held.push((slot, None));
            } else {
                let holds = self.row_local_rules_hold(slot);
                held.push((slot, Some(holds)));
            }
        }
        HavocStart { cells, trust, held }
    }

    /// See `begin_havoc`.
    fn end_havoc(&mut self, start: HavocStart) {
        let live = self.live.clone();
        let rules = self.rules;
        let trusted = |r: usize| rules[r].row_local || start.trust.as_ref().is_some_and(|t| t[r]);
        for (slot, before) in start.held {
            let after = match before {
                Some(before) => {
                    let after = self.row_local_rules_hold(slot);
                    BoolExpr::implies(BoolExpr::and(vec![live.clone(), before]), after)
                }
                None => {
                    let ridx = self.slots[slot].ridx;
                    let kept: Vec<usize> = (0..rules.len()).filter(|&r| rules[r].ridx == ridx && trusted(r)).collect();
                    let holds = self.rules_hold_now(slot, &kept);
                    BoolExpr::implies(live.clone(), holds)
                }
            };
            self.store.constrain(after);
        }
        for (r, rule) in rules.iter().enumerate() {
            if !trusted(r) && start.cells.iter().any(|&(t, c)| rule.reads(t, c)) && !self.window_distrusted.contains(&r) {
                self.window_distrusted.push(r);
            }
        }
        self.havocking = false;
    }

    /// Can no statement of the flow have broken a rule on the row since the window start
    /// (where it satisfied them)? Only havocs trusted to keep its rules changed what they
    /// read: no flow statement wrote a cell of the row a rule reads, nor a cell of another row
    /// a rule may read through a reference. (Deleting the row itself breaks no rule.)
    fn untouched_by_flow(&self, slot: usize) -> bool {
        let s = &self.slots[slot];
        !s.may_break_rules
            && !self.flow_may_have_broken(s.ridx)
            && !self.window_distrusted.iter().any(|&r| self.rules[r].ridx == s.ridx)
            && !self
                .rules
                .iter()
                .any(|r| r.ridx == s.ridx && s.flow_written.iter().any(|&c| c != Cell::Alive && r.reads(s.ridx, c)))
    }

    /// Did a statement of the flow change, since the window start, a cell some rule of type
    /// `ridx` may read on a row other than the one it is about (through a reference)?
    fn flow_may_have_broken(&self, ridx: usize) -> bool {
        self.rules.iter().filter(|r| r.ridx == ridx).any(|r| {
            self.window_writes.iter().any(|&(t, c)| r.reads(t, c) && (t != ridx || r.foreign_types.contains(&ridx)))
        })
    }

    /// A row the callee may have created. The callee is checked on its own, so the row
    /// satisfies the rules right after the call, but not necessarily at the caller's commit:
    /// the caller may still change rows the new row's rules read (`t.src.balance >=
    /// t.amount` after lowering the source's balance). So it is a new row with unknown values
    /// that satisfy the rules now, checked like a created row at the next commit point. It
    /// stands for every row the callee creates of the type (each one is arbitrary alike),
    /// and `let r = call X()` may return it.
    fn bind_call_created_row(&mut self, ridx: usize, callee: &str, loc: SrcLoc) -> usize {
        let name = format!("{} created by {}", self.verifier.spec.resources[ridx].name, callee);
        let slot = self.new_slot(ridx, &name, SlotKind::CreatedByCall);
        let created = BoolExpr::and(vec![self.live.clone(), self.store.fresh_bool()]);
        let created = self.store.named(created);
        self.set_cell(slot, Cell::Alive, Val::Bool(created.clone()), true);
        self.slots[slot].note_write(Cell::Alive, loc);
        self.note_type_changed(ridx, Cell::Alive);
        let rules = self.rules;
        for rule in rules.iter().filter(|r| r.ridx == ridx) {
            let holds = self.rule_holds_on(rule, slot, false);
            self.store.constrain(BoolExpr::implies(created.clone(), holds));
        }
        slot
    }

    /// Ensures duplicate-run checks have at least one existing witness row for `ridx` when a
    /// type-wide mutation (`call`, `for` loop, or `delete R by(key)`) touches `ridx` without any
    /// bound handle of that type.
    fn ensure_type_witness_slot(&mut self, ridx: usize) {
        if !self.model_concurrency && self.slots_of_type(ridx).is_empty() {
            let name = format!("some {}", self.verifier.spec.resources[ridx].name);
            self.new_slot(ridx, &name, SlotKind::Existing);
        }
    }

    fn record_cell_write(&mut self, slot: usize, cell: Cell, loc: SrcLoc) {
        self.cell_writes.push(CellWrite { slot, cell, loc });
    }

    fn snapshot_relevant_slots(&self, relevant_types: &[usize]) -> Vec<(usize, RowValues)> {
        (0..self.slots.len())
            .filter(|&s| relevant_types.contains(&self.slots[s].ridx))
            .map(|s| (s, self.slots[s].cur.clone()))
            .collect()
    }

    fn slots_unchanged_since(&self, relevant_types: &[usize], slots_after: &[(usize, RowValues)]) -> BoolExpr {
        let mut conds = Vec::new();
        for (slot, after_1) in slots_after {
            conds.push(row_values_equal(&self.slots[*slot].cur, after_1));
        }
        for slot in 0..self.slots.len() {
            if !relevant_types.contains(&self.slots[slot].ridx) || slots_after.iter().any(|(s, _)| *s == slot) {
                continue;
            }
            let s = &self.slots[slot];
            if s.created {
                conds.push(BoolExpr::not(s.cur.alive.clone()));
            } else {
                conds.push(row_values_equal(&s.cur, &s.initial.0));
            }
        }
        BoolExpr::and(conds)
    }

    fn callee_relevant_types(&self, root_cidx: usize, summary: &BodyEffects) -> Vec<usize> {
        let spec = self.verifier.spec;
        let flows = &self.verifier.summary;
        let mut types = Vec::new();
        for (t, _) in &summary.type_cells {
            push_unique(&mut types, *t);
        }
        for &t in &summary.created_types {
            push_unique(&mut types, t);
        }
        let mut stack = vec![root_cidx];
        let mut visited = vec![false; spec.actions.len()];
        visited[root_cidx] = true;
        while let Some(aidx) = stack.pop() {
            for p in &spec.actions[aidx].params {
                if let Some(t) = resource_type(&p.ty) {
                    push_unique(&mut types, t);
                }
            }
            for stmts in flows.branch_stmts(aidx) {
                collect_stmt_types(spec, stmts, &mut types, &mut stack, &mut visited);
            }
        }
        types
    }

    fn loop_relevant_types(
        &self,
        ridx: usize,
        filter_values: &[Option<Expr>],
        body: &[Stmt],
        effects: &BodyEffects,
    ) -> Vec<usize> {
        let spec = self.verifier.spec;
        let flows = &self.verifier.summary;
        let mut types = vec![ridx];
        for (t, _) in &effects.type_cells {
            push_unique(&mut types, *t);
        }
        for &t in &effects.created_types {
            push_unique(&mut types, t);
        }
        for expr in filter_values.iter().flatten() {
            collect_read_types(expr, &mut types);
        }
        let mut stack = Vec::new();
        let mut visited = vec![false; spec.actions.len()];
        collect_stmt_types(spec, body, &mut types, &mut stack, &mut visited);
        while let Some(aidx) = stack.pop() {
            for p in &spec.actions[aidx].params {
                if let Some(t) = resource_type(&p.ty) {
                    push_unique(&mut types, t);
                }
            }
            for stmts in flows.branch_stmts(aidx) {
                collect_stmt_types(spec, stmts, &mut types, &mut stack, &mut visited);
            }
        }
        types
    }

    /// The handle's row gets unknown values in `cells` (staying valid if it was: see
    /// `begin_havoc`).
    fn havoc_handle_cells(&mut self, handle: usize, cells: &[Cell], guard: &BoolExpr, loc: SrcLoc) {
        let ridx = self.handles[handle].ridx;
        // The havoc keeps the row-local rules together (constrained below) unless it may
        // revive a row; not each one on its own (see `proven_by_steps`).
        let keeps_row_local = !cells.contains(&Cell::Alive);
        let targets = self.write_targets(handle);
        let step = self.begin_step(ridx, &targets, cells, keeps_row_local);
        // One unknown value per option: its copies get the same one.
        let mut unknowns: Vec<Vec<Option<Val>>> = vec![vec![None; cells.len()]; self.handles[handle].options.len()];
        for target in &targets {
            let slot = target.slot;
            self.pending.note_change_without_step(slot, keeps_row_local);
            let when = BoolExpr::and(vec![target.chosen.clone(), self.live.clone()]);
            for (i, &cell) in cells.iter().enumerate() {
                let Some(old) = self.slots[slot].cur.get(cell) else { continue };
                let unknown = match &unknowns[target.option][i] {
                    Some(v) => v.clone(),
                    None => self.unknown_value(ridx, cell, &old),
                };
                unknowns[target.option][i] = Some(unknown.clone());
                let merged = self.store.ite(&when, unknown, old);
                self.set_cell(slot, cell, merged, true);
                self.slots[slot].note_write(cell, loc);
                self.slots[slot].note_handle_write(cell);
                self.record_cell_write(slot, cell, loc);
            }
        }
        self.finish_step(step, guard, None);
        for &cell in cells {
            self.note_type_changed(ridx, cell);
        }
    }

    /// Every row of each listed type gets unknown values in the listed cells (rows valid before
    /// stay valid: see `begin_havoc`), including rows bound later (`TypeWideChange`).
    fn havoc_type_cells(&mut self, type_cells: &[(usize, Cell)], guard: &BoolExpr, loc: Option<SrcLoc>) {
        for ridx in dedup(type_cells.iter().map(|(t, _)| *t)) {
            let cells: Vec<Cell> = type_cells.iter().filter(|(t, _)| *t == ridx).map(|(_, c)| *c).collect();
            self.ensure_type_witness_slot(ridx);
            for slot in self.slots_of_type(ridx) {
                let live = self.live.clone();
                for &cell in &cells {
                    let Some(old) = self.slots[slot].cur.get(cell) else { continue };
                    let unknown = self.unknown_value(ridx, cell, &old);
                    let merged = self.store.ite(&live, unknown, old);
                    self.set_cell(slot, cell, merged, true);
                    if let Some(loc) = loc {
                        self.slots[slot].note_write(cell, loc);
                        self.record_cell_write(slot, cell, loc);
                    }
                }
                // A havocked existence could revive a deleted (invalid) row.
                self.pending.note_change_without_step(slot, !cells.contains(&Cell::Alive));
            }
            for &cell in &cells {
                self.note_type_changed(ridx, cell);
            }
            push_unique(&mut self.pending.type_havocs, ridx);
            // Each slot got its own unknown values; copies of one row must agree.
            for slot in self.slots_of_type(ridx) {
                self.link_to_earlier_copies(slot, &cells, false);
            }
            self.type_wide_changes.push(TypeWideChange::Havoc { ridx, cells, guard: guard.clone() });
        }
    }

    /// `delete R by(key)`: rows of R matching `key` are deleted afterwards, bound or not.
    fn delete_some_rows(&mut self, ridx: usize, key_expr: &Expr, guard: &BoolExpr, loc: SrcLoc) {
        let key = self.eval(key_expr).into_int();
        self.ensure_type_witness_slot(ridx);
        for slot in self.slots_of_type(ridx) {
            let matches_key = self.static_application(StaticFn::KeyDelete(ridx), vec![self.slots[slot].id.clone(), key.clone()]);
            let deleted = BoolExpr::and(vec![self.live.clone(), matches_key]);
            let alive = BoolExpr::and(vec![self.slots[slot].cur.alive.clone(), BoolExpr::not(deleted)]);
            let alive = self.store.named(alive);
            self.set_cell(slot, Cell::Alive, Val::Bool(alive), false);
            self.slots[slot].note_write(Cell::Alive, loc);
            self.record_cell_write(slot, Cell::Alive, loc);
        }
        // Copies of one row are deleted together.
        for slot in self.slots_of_type(ridx) {
            self.link_to_earlier_copies(slot, &[Cell::Alive], false);
        }
        self.note_type_changed(ridx, Cell::Alive);
        self.type_wide_changes.push(TypeWideChange::Kill { ridx, key, guard: guard.clone() });
    }

    /// `upsert R {...}`: an existing row is updated, or (if none matches, or the matching row
    /// was deleted) a new row starts in the initial state. A duplicate run finds the row that
    /// the first run inserted or updated, unless the first run deleted it (in which case
    /// `!cur.alive` resets `.state` to `initial`) or never executed this `upsert` at all.
    fn upsert(&mut self, handle: usize, fields: &[(String, Expr)], guard: &BoolExpr, loc: SrcLoc) {
        let ridx = self.handles[handle].ridx;
        if let Some(initial) = self.verifier.spec.resources[ridx].initial_state_idx {
            let first_ran = match self.environment(loc, "upsert_ran", |_| Binding::Scalar(Val::Bool(guard.clone()))) {
                Binding::Scalar(Val::Bool(b)) => b,
                _ => BoolExpr::False,
            };
            let base_no_match = match self.environment(loc, "upsert_no_match", |ex| Binding::Scalar(Val::Bool(ex.store.fresh_bool()))) {
                Binding::Scalar(Val::Bool(b)) => b,
                _ => BoolExpr::False,
            };
            // On replay after the first run executed this upsert (`first_ran` holds), the row
            // slot was already chosen (`no_match` is false); if the first run never reached this
            // upsert (`!first_ran`), `base_no_match` still applies.
            let no_match = if self.replaying {
                BoolExpr::and(vec![BoolExpr::not(first_ran), base_no_match])
            } else {
                base_no_match
            };
            self.write_each(
                handle,
                Cell::State,
                |ex, slot| {
                    let cur = ex.slots[slot].cur.clone();
                    let inserted = BoolExpr::or(vec![no_match.clone(), BoolExpr::not(cur.alive.clone())]);
                    let old_state = cur.state.clone().map_or(Val::Int(LinExpr::constant(0)), Val::Int);
                    ex.store.ite(&inserted, Val::Int(LinExpr::constant(initial as i64)), old_state)
                },
                guard,
                loc,
            );
        }
        self.write_each(handle, Cell::Alive, |_, _| Val::Bool(BoolExpr::True), guard, loc);
        self.apply_initializers(handle, fields, guard, loc);
    }

    fn apply_initializers(&mut self, handle: usize, fields: &[(String, Expr)], guard: &BoolExpr, loc: SrcLoc) {
        for (fname, value) in fields {
            if let Some(cell) = field_cell_of(self.verifier.spec, self.handles[handle].ridx, fname) {
                self.assign(handle, cell, value, guard, loc);
            }
        }
    }

    fn bind_optional(&mut self, var_name: &Option<String>, binding: Binding) {
        if let Some(v) = var_name {
            self.bindings.push((v.clone(), binding));
        }
    }

    /// `handle.cell = value`. The value is evaluated once per row the handle may be, with the
    /// handle's own reads taken from that row: `x.n = x.n + 1` then updates row `r` to
    /// `r.n + 1` rather than to "whatever x reads, plus one", which keeps chains of writes
    /// through possibly-aliased handles easy for the solver.
    fn assign(&mut self, handle: usize, cell: Cell, value: &Expr, guard: &BoolExpr, loc: SrcLoc) {
        if self.handles[handle].options.len() == 1 {
            let v = self.eval(value);
            return self.write_each(handle, cell, |_, _| v.clone(), guard, loc);
        }
        self.write_each(
            handle,
            cell,
            |ex, slot| {
                let saved = ex.focus.replace((handle, slot));
                let v = ex.eval(value);
                ex.focus = saved;
                v
            },
            guard,
            loc,
        );
    }

    /// Stores `value_on(slot)` into the cell of every row the handle may be, where it is that
    /// row, and the same value into the copies of that row (see `write_targets`): they hold
    /// the same values wherever they are that row, and evaluating again through a copy's own
    /// reference fields would bind new reference rows for nothing. `guard` is the statement's
    /// path condition (for the write step).
    fn write_each(
        &mut self,
        handle: usize,
        cell: Cell,
        mut value_on: impl FnMut(&mut Self, usize) -> Val,
        guard: &BoolExpr,
        loc: SrcLoc,
    ) {
        let ridx = self.handles[handle].ridx;
        let targets = self.write_targets(handle);
        let options: Vec<usize> = self.handles[handle].options.iter().map(|(slot, _)| *slot).collect();
        let option_values: Vec<Val> = options.into_iter().map(|slot| value_on(self, slot)).collect();
        let values: Vec<Val> = targets.iter().map(|t| option_values[t.option].clone()).collect();
        // Deleting a row cannot make a rule fail (rules only constrain existing rows).
        let deletes = cell == Cell::Alive && values.iter().all(|v| matches!(v, Val::Bool(BoolExpr::False)));
        let step = if deletes { None } else { self.begin_step(ridx, &targets, &[cell], false) };
        for (target, value) in targets.iter().zip(values.iter().cloned()) {
            let slot = target.slot;
            let Some(old) = self.slots[slot].cur.get(cell) else { continue };
            let when = BoolExpr::and(vec![target.chosen.clone(), self.live.clone()]);
            let merged = self.store.ite(&when, value, old);
            self.set_cell(slot, cell, merged, true);
            self.slots[slot].note_write(cell, loc);
            self.slots[slot].note_handle_write(cell);
            if !self.slots[slot].flow_written.contains(&cell) {
                self.slots[slot].flow_written.push(cell);
            }
            self.cell_writes.push(CellWrite { slot, cell, loc });
        }
        self.finish_step(step, guard, Some((cell, &values)));
        self.pending.last_write = Some(loc);
        self.note_type_changed(ridx, cell);
    }

    /// The rows a write through the handle may change: its options, and for an option bound
    /// by reference every other reference row of its type with an equal id. Such rows are
    /// copies of one row (`bind_reference` keeps them apart for cheap reads), so a write to
    /// one must reach all of them, or a later read through another copy would see the row's
    /// old values.
    pub(super) fn write_targets(&mut self, handle: usize) -> Vec<WriteTarget> {
        let options = self.handles[handle].options.clone();
        let mut targets: Vec<WriteTarget> = options
            .iter()
            .enumerate()
            .map(|(option, (slot, chosen))| WriteTarget { slot: *slot, chosen: chosen.clone(), option })
            .collect();
        for (option, (slot, chosen)) in options.iter().enumerate() {
            for copy in self.possible_copies(*slot) {
                let same = self.same_reference_id(*slot, copy);
                targets.push(WriteTarget { slot: copy, chosen: BoolExpr::and(vec![chosen.clone(), same]), option });
            }
        }
        targets
    }

    /// The other reference rows of the slot's type that may be the same row (a reference row
    /// only shares its row with other reference rows: see `bind_reference`).
    fn possible_copies(&self, slot: usize) -> Vec<usize> {
        let s = &self.slots[slot];
        if !s.by_reference {
            return Vec::new();
        }
        self.slots_of_type(s.ridx)
            .into_iter()
            .filter(|&other| other != slot && self.slots[other].by_reference)
            .filter(|&other| !matches!(BoolExpr::eq_lin(&s.id, &self.slots[other].id), BoolExpr::False))
            .collect()
    }

    /// Is the slot's current value of `cell` another expression than its window-start value?
    fn changed_since_pre(&self, slot: usize, cell: Cell) -> bool {
        let s = &self.slots[slot];
        match (s.pre.get(cell), s.cur.get(cell)) {
            (Some(pre), Some(cur)) => !same_val(&pre, &cur),
            _ => true,
        }
    }

    /// "Two reference rows are copies of one row": their ids are equal. Exactly that (not
    /// merely implied by it): a write to one row must not reach a row with another id.
    fn same_reference_id(&mut self, a: usize, b: usize) -> BoolExpr {
        let key = (a.min(b), a.max(b));
        if let Some(same) = self.same_reference_ids.get(&key) {
            return same.clone();
        }
        let same = BoolExpr::eq_lin(&self.slots[a].id, &self.slots[b].id);
        let same = self.store.named(same);
        self.same_reference_ids.insert(key, same.clone());
        self.cache_log.push(CachedDefinition::SameReferenceId(key));
        same
    }

    /// "Where `slot` and an earlier reference row it may be a copy of have equal ids, their
    /// `cells` are equal" (window-start values with `pre`, else current ones), for each such
    /// row, as links (`ConstraintStore::link`): quadratic in the reference rows of a type, but
    /// only the few pairs a model makes equal reach the solver. Stated after every change that
    /// gave copies values of their own (allocation, rebase, type-wide changes); handle writes
    /// reach every copy directly (`write_targets`).
    fn link_to_earlier_copies(&mut self, slot: usize, cells: &[Cell], pre: bool) {
        for other in self.possible_copies(slot).into_iter().filter(|&other| other < slot) {
            self.link_to_earlier_copy(slot, other, cells, pre);
        }
    }

    fn link_to_earlier_copy(&mut self, slot: usize, other: usize, cells: &[Cell], pre: bool) {
        let (mine, theirs) = if pre {
            (&self.slots[slot].pre, &self.slots[other].pre)
        } else {
            (&self.slots[slot].cur, &self.slots[other].cur)
        };
        let pairs: Vec<(Val, Val)> = cells.iter().filter_map(|&cell| Some((mine.get(cell)?, theirs.get(cell)?))).collect();
        let ids = [self.slots[slot].id.clone(), self.slots[other].id.clone()];
        for (a, b) in pairs {
            self.store.link(&ids, &a, &b);
        }
    }

    /// A new reference row's current values, where it is a copy of an earlier reference row
    /// (its window-start values are linked already): cells either changed since the window
    /// start must agree. An earlier row written through a handle since then is copied exactly,
    /// `ite(same_id, earlier, own)`: a link would require the new row's own replay of the
    /// type-wide changes (valid, since it started valid) to equal a row the flow may have
    /// broken. Rows changed by type-wide changes only (the same ones, from equal values) are
    /// linked.
    fn match_earlier_copies_now(&mut self, slot: usize) {
        let earlier: Vec<usize> = self.possible_copies(slot).into_iter().filter(|&other| other < slot).collect();
        let (unwritten, written): (Vec<usize>, Vec<usize>) =
            earlier.into_iter().partition(|&other| self.slots[other].handle_written.is_empty());
        if !written.is_empty() {
            let own = self.slots[slot].cur.clone();
            let copies: Vec<(usize, RowValues)> = written.into_iter().map(|other| (other, self.slots[other].cur.clone())).collect();
            self.slots[slot].cur = self.take_over_copies(slot, own.clone(), &copies);
            self.slots[slot].took_over = Some((own, copies));
        }
        // Linked with the values taken over: those are the row's current values.
        for other in unwritten {
            let cells = self.slots[slot].cur.cells();
            let changed: Vec<Cell> =
                cells.into_iter().filter(|&c| self.changed_since_pre(slot, c) || self.changed_since_pre(other, c)).collect();
            self.link_to_earlier_copy(slot, other, &changed, false);
        }
    }

    /// `own` (values of reference row `slot`), where its id equals that of an earlier copy in
    /// `copies` (with the copy's values), replaced by the copy's values: in every cell either
    /// changed since the window start.
    ///
    /// Per cell, one value `taken` stands for "the copy's value": `ite(same as some copy,
    /// taken, own)`, with `taken` linked to each copy's value (`ConstraintStore::link`, only
    /// stated where a model makes the rows one row). Picking among the copies with an `ite`
    /// per copy instead made every new reference row's values a chain as long as the copies
    /// before it, quadratic in the reference rows of a type.
    fn take_over_copies(&mut self, slot: usize, mut own: RowValues, copies: &[(usize, RowValues)]) -> RowValues {
        let own_pre = self.slots[slot].pre.clone();
        let unchanged = |value: &Val, pre: &RowValues, cell: Cell| pre.get(cell).is_some_and(|p| same_val(value, &p));
        for cell in own.cells() {
            let Some(my_value) = own.get(cell) else { continue };
            let changed: Vec<(usize, Val)> = copies
                .iter()
                .filter_map(|(other, theirs)| Some((*other, theirs.get(cell)?)))
                .filter(|(other, their_value)| {
                    !unchanged(&my_value, &own_pre, cell) || !unchanged(their_value, &self.slots[*other].pre, cell)
                })
                .collect();
            if changed.is_empty() {
                continue;
            }
            let taken = self.store.fresh_like(&my_value);
            let mut same_as_some = Vec::new();
            for (other, their_value) in changed {
                let ids = [self.slots[slot].id.clone(), self.slots[other].id.clone()];
                self.store.link(&ids, &taken, &their_value);
                same_as_some.push(self.same_reference_id(other, slot));
            }
            let same_as_some = self.store.named(BoolExpr::or(same_as_some));
            let value = self.store.ite(&same_as_some, taken, my_value);
            own.set(cell, value);
        }
        own
    }

    /// The values of `slot` on a path that never bound it, given the values `earlier` has
    /// there for every lower slot. A row bound by one `if` arm is still a row on the other
    /// arm's paths; a reference row that took over the writes of earlier copies must agree
    /// with what those copies hold on that path, not with what they held in the binding arm.
    fn values_where_unbound(&mut self, slot: usize, earlier: &[(RowValues, u64)]) -> (RowValues, u64) {
        let initial = self.slots[slot].initial.clone();
        let Some((own, copies_then)) = self.slots[slot].took_over.clone() else { return initial };
        let copies_here: Vec<(usize, RowValues)> =
            copies_then.iter().map(|(other, _)| (*other, earlier[*other].0.clone())).collect();
        let same_as_when_bound = copies_then.iter().zip(&copies_here).all(|((_, then), (_, here))| {
            then.cells().into_iter().all(|c| match (then.get(c), here.get(c)) {
                (Some(a), Some(b)) => same_val(&a, &b),
                (a, b) => a.is_none() && b.is_none(),
            })
        });
        if same_as_when_bound {
            return initial;
        }
        let values = self.take_over_copies(slot, own, &copies_here);
        (values, self.new_stamp())
    }

    /// The values of every slot in a saved branch state, including slots allocated after it
    /// was saved (`values_where_unbound`).
    fn complete_branch_cells(&mut self, cells: &[(RowValues, u64)]) -> Vec<(RowValues, u64)> {
        let mut complete = cells.to_vec();
        for slot in cells.len()..self.slots.len() {
            let values = self.values_where_unbound(slot, &complete);
            complete.push(values);
        }
        complete
    }

    fn set_cell(&mut self, slot: usize, cell: Cell, value: Val, dirty: bool) {
        let stamp = self.new_stamp();
        let s = &mut self.slots[slot];
        s.cur.set(cell, value);
        s.stamp = stamp;
        let ridx = s.ridx;
        self.pending.mark(dirty.then_some(slot), ridx, cell);
        self.observed_since_rebase = true;
    }

    fn note_type_changed(&mut self, ridx: usize, cell: Cell) {
        push_unique(&mut self.mutated_types, ridx);
        if self.havocking {
            push_unique_pair(&mut self.window_havocs, (ridx, cell));
        } else {
            push_unique_pair(&mut self.window_writes, (ridx, cell));
        }
        self.pending.mark(None, ridx, cell);
        self.change_counter += 1;
        self.cell_epochs.insert((ridx, cell), self.change_counter);
    }

    fn new_stamp(&mut self) -> u64 {
        self.next_stamp += 1;
        self.next_stamp
    }

    fn next_env_key(&mut self, loc: SrcLoc, kind: &'static str) -> EnvKey {
        let site = (loc.file, loc.line, loc.col, kind);
        let occurrence = self.environment_occurrences.entry(site).or_insert(0);
        let key = (site.0, site.1, site.2, site.3, *occurrence);
        *occurrence += 1;
        key
    }

    /// Allocates an environment value on the first run and returns the same one when a
    /// duplicate run reaches the same statement again.
    fn environment(&mut self, loc: SrcLoc, kind: &'static str, alloc: impl FnOnce(&mut Self) -> Binding) -> Binding {
        let key = self.next_env_key(loc, kind);
        if self.replaying {
            if let Some(binding) = self.environment.get(&key) {
                return binding.clone();
            }
        }
        let binding = alloc(self);
        if !self.replaying {
            self.environment.insert(key, binding.clone());
        }
        binding
    }

    /* ---- Rows ---- */

    fn slots_of_type(&self, ridx: usize) -> Vec<usize> {
        (0..self.slots.len()).filter(|&s| self.slots[s].ridx == ridx).collect()
    }

    /// A row that exists before the flow runs (or, for `upsert`, may not): any row of R, so
    /// either one of the rows bound so far or a new one. `guard`: where the statement runs.
    fn bind_existing_row(&mut self, ridx: usize, name: &str, require_alive: bool, guard: &BoolExpr) -> usize {
        self.select_row(ridx, name, require_alive, &[], guard)
    }

    /// Like `bind_existing_row`, for a row that satisfied `filters` when it was selected (a
    /// query or loop `by(col == value)`). An earlier row whose known values contradict the
    /// filters is not offered at all: two queries for `note == 0` and `note == 1` cannot
    /// return the same unchanged row.
    ///
    /// Every constraint of the selection (the filter matches, exactly one row is chosen, it
    /// exists) only holds where the statement runs (`guard`): a query in an `if` arm, in a loop
    /// that may run zero times, or one that finds no row on other paths must not restrict the
    /// paths that never ran it (`query Account by(tier == 99)` would otherwise rule out every
    /// path where an argument is 99).
    fn select_row(&mut self, ridx: usize, name: &str, require_alive: bool, filters: &[QueryFilter], guard: &BoolExpr) -> usize {
        let mut earlier = Vec::new();
        for slot in self.slots_of_type(ridx) {
            if self.contradicts_known_constants(slot, filters, guard) {
                continue;
            }
            let matches = self.filters_hold(slot, filters);
            if !self.contradicts_known_facts(slot, &matches, guard) {
                earlier.push((slot, matches));
            }
        }
        let own = self.new_slot(ridx, name, SlotKind::Existing);
        let own_matches = self.filters_hold(own, filters);
        // Facts of a handle's own row hold wherever the row is used (see `introduced_by`),
        // provided the selection ran.
        self.slots[own].facts.push((guard.clone(), own_matches.clone()));
        for (value, constant) in self.constant_field_filters(own, filters) {
            self.slots[own].known_constants.push((guard.clone(), value, constant));
        }
        // Where the selection runs, it finds a row. A query may find none, and the flow then
        // ends there: "it found one" is a flow assumption from this statement on, not a stored
        // constraint, or checks of earlier points (a dead branch, a commit before the query)
        // would lose the paths where it finds none.
        let may_find_nothing = !filters.is_empty() || (require_alive && !matches!(self.slots[own].cur.alive, BoolExpr::True));
        let ran = if may_find_nothing {
            let found = self.store.fresh_bool();
            // A `query` statement finding nothing ends the flow like a `return`: outside a
            // transaction, the writes made so far are final there.
            if let Some(loc) = self.query_stmt_loc.take().filter(|_| self.tx_depth == 0) {
                let none = self.store.named(BoolExpr::and(vec![guard.clone(), BoolExpr::not(found.clone())]));
                if self.check_rules {
                    self.check_pending_rules(Checkpoint::Commit, &none, loc);
                }
                self.record_duplicate_commit(&none);
            }
            self.continue_only_where(guard, found.clone());
            BoolExpr::and(vec![guard.clone(), found])
        } else {
            guard.clone()
        };
        let ran = self.store.named(ran);
        if earlier.is_empty() {
            self.store.constrain(BoolExpr::implies(ran, own_matches));
            return self.certain_handle(own);
        }
        let mut options = Vec::new();
        for (slot, matches) in earlier {
            let chosen = self.store.fresh_bool();
            self.store.constrain(BoolExpr::implies(chosen.clone(), matches));
            // Another handle's own row is only a row at all where that handle chose it.
            if let Some(introduced) = self.slots[slot].introduced_by.clone() {
                self.store.constrain(BoolExpr::implies(chosen.clone(), introduced));
            }
            options.push((slot, chosen));
        }
        let own_chosen = self.store.fresh_bool();
        self.store.constrain(BoolExpr::implies(own_chosen.clone(), own_matches));
        self.slots[own].introduced_by = Some(own_chosen.clone());
        options.push((own, own_chosen.clone()));
        let chosen: Vec<BoolExpr> = options.iter().map(|(_, c)| c.clone()).collect();
        // Where the statement does not run (or finds no row), no choice holds: the handle
        // denotes no row, so it neither forces filters on earlier rows nor makes its own row a
        // row of the flow.
        self.constrain_exactly_one_where(&chosen, &ran);
        self.distinct_rows.push(BoolExpr::implies(ran, own_chosen));
        if require_alive {
            for (slot, chosen) in &options {
                let alive = self.slots[*slot].cur.alive.clone();
                self.store.constrain(BoolExpr::implies(chosen.clone(), alive));
            }
        }
        self.add_handle(ridx, options)
    }

    /// The `by(...)` filters of a query: `col == value` columns, values evaluated now.
    fn query_filters(&mut self, ridx: usize, cols: &[String], values: &[Option<Expr>]) -> Vec<QueryFilter> {
        let mut filters = Vec::new();
        for (col, value) in cols.iter().zip(values) {
            let (Some(value), Some(cell)) = (value, field_cell_of(self.verifier.spec, ridx, col)) else { continue };
            filters.push(QueryFilter { ridx, cell, value: self.eval(value), expr: value.clone() });
        }
        filters
    }

    /// Does the row's current values satisfy every filter?
    fn filters_hold(&mut self, slot: usize, filters: &[QueryFilter]) -> BoolExpr {
        let mut holds = Vec::new();
        for f in filters {
            let Some(cell_value) = self.slots[slot].cur.get(f.cell) else { continue };
            holds.push(match (&cell_value, &f.value) {
                (Val::Int(cell_value), Val::Int(wanted)) if f.cell == Cell::State => {
                    // A state filter also matches lower-layer states mapped to the wanted one.
                    let column = Expr {
                        loc: f.expr.loc,
                        kind: ExprKind::IntLit(0),
                        ty: ValueType::State { res_idx: f.ridx },
                        origin_layer: f.expr.origin_layer,
                    };
                    self.verifier
                        .eval_projected_state_eq(f.expr.origin_layer, &column, &f.expr, cell_value, wanted)
                        .unwrap_or_else(|| BoolExpr::eq_lin(cell_value, wanted))
                }
                (a, b) => val_equal(a, b),
            });
        }
        BoolExpr::and(holds)
    }

    /// `(the row's current field value, constant)` for every `field == constant` filter.
    fn constant_field_filters(&self, slot: usize, filters: &[QueryFilter]) -> Vec<(LinExpr, i64)> {
        let mut out = Vec::new();
        for f in filters {
            let (Cell::Field(_), Val::Int(wanted)) = (f.cell, &f.value) else { continue };
            if let (Some(Val::Int(value)), true) = (self.slots[slot].cur.get(f.cell), wanted.terms.is_empty()) {
                out.push((value, wanted.constant));
            }
        }
        out
    }

    /// Does a `field == constant` filter contradict a constant the row's unchanged field was
    /// known to have (see `known_constants`)? A syntactic shortcut for `contradicts_known_facts`.
    fn contradicts_known_constants(&self, slot: usize, filters: &[QueryFilter], guard: &BoolExpr) -> bool {
        let known = &self.slots[slot].known_constants;
        if known.is_empty() {
            return false;
        }
        self.constant_field_filters(slot, filters).into_iter().any(|(value, wanted)| {
            known.iter().any(|(fact_guard, known_value, constant)| {
                *constant != wanted && *known_value == value && self.fact_applies(fact_guard, guard)
            })
        })
    }

    /// Does a fact established under `fact_guard` hold wherever a statement under `guard` runs?
    fn fact_applies(&self, fact_guard: &BoolExpr, guard: &BoolExpr) -> bool {
        matches!(fact_guard, BoolExpr::True)
            || same_bool(fact_guard, guard)
            || self.enclosing_guards.iter().any(|g| same_bool(fact_guard, g))
    }

    /// Is `condition` on the row impossible given what is known about its values for sure (a
    /// cheap check on a handful of formulas, not the whole flow)? Only facts of selections that
    /// ran wherever a statement under `guard` runs count: those made unconditionally, under
    /// `guard` itself, or under a guard of an enclosing statement.
    fn contradicts_known_facts(&self, slot: usize, condition: &BoolExpr, guard: &BoolExpr) -> bool {
        if matches!(condition, BoolExpr::True | BoolExpr::False) {
            return matches!(condition, BoolExpr::False);
        }
        let mut formulas: Vec<BoolExpr> = self.slots[slot]
            .facts
            .iter()
            .filter(|(g, _)| self.fact_applies(g, guard))
            .map(|(_, fact)| fact.clone())
            .collect();
        if formulas.is_empty() {
            return false;
        }
        formulas.push(condition.clone());
        matches!(self.store.solve_alone(formulas), SatResult::Unsat)
    }

    /// Exactly one of `choices` holds where `ran` does, none elsewhere. Sequential encoding:
    /// `seen_i` = "one of the first i holds", and a choice may only hold if none before it
    /// does (linear, not quadratic, in the number of rows a handle may be: deeply nested loops
    /// bind hundreds of rows).
    fn constrain_exactly_one_where(&mut self, choices: &[BoolExpr], ran: &BoolExpr) {
        let mut seen_before = BoolExpr::False;
        for choice in choices {
            let allowed = BoolExpr::and(vec![ran.clone(), BoolExpr::not(seen_before.clone())]);
            self.store.constrain(BoolExpr::implies(choice.clone(), allowed));
            let seen = BoolExpr::or(vec![seen_before, choice.clone()]);
            seen_before = self.store.named(seen);
        }
        self.store.constrain(BoolExpr::implies(ran.clone(), seen_before));
    }

    /// The row whose id is `id` (a reference value): one of the rows bound so far with that id,
    /// or a row of its own.
    ///
    /// Only rows bound otherwise (parameters, queries, created rows) are offered, so
    /// `t.src == a` makes `t.src.f` read `a.f`. Earlier reference rows are not: offering them,
    /// every rule assumption on a row adds a referenced row and each later reference would read
    /// through a choice among all of them. A new reference row whose id equals an earlier
    /// reference row's is a *copy* of that row instead: it starts with its values
    /// (`link_to_earlier_copies`) and every write reaches all copies (`write_targets`).
    /// Forgetting that would let `a.owner == b.owner` read two unrelated rows: extra behaviour
    /// that hides dead branches and liveness traps, and reports rules broken by copying a
    /// reference (`c.owner = b.owner`).
    ///
    /// The own row is only a row of its own where the id matches none of the offered rows
    /// (`introduced_by`). Elsewhere it is a stale duplicate of the matching row (writes through
    /// that row's handles do not reach it): it must never be chosen or checked there.
    /// Rows bound later get labels distinct from every reference id (`new_slot`), so the
    /// resolution stays valid for the rest of the flow.
    fn bind_reference(&mut self, ridx: usize, id: LinExpr) -> usize {
        if let Some(&(_, _, h)) = self.reference_handles.iter().rev().find(|(t, i, _)| *t == ridx && *i == id) {
            return h;
        }
        let mut options = Vec::new();
        for slot in self.slots_of_type(ridx) {
            if self.slots[slot].by_reference {
                continue;
            }
            let same = BoolExpr::eq_lin(&id, &self.slots[slot].id);
            let same = match &self.slots[slot].introduced_by {
                Some(introduced) => BoolExpr::and(vec![same, introduced.clone()]),
                None => same,
            };
            match same {
                BoolExpr::True => {
                    let h = self.certain_handle(slot);
                    self.reference_handles.push((ridx, id, h));
                    return h;
                }
                BoolExpr::False => {}
                same => options.push((slot, self.store.named(same))),
            }
        }
        let none_of_them = BoolExpr::and(options.iter().map(|(_, c)| BoolExpr::not(c.clone())).collect());
        let none_of_them = self.store.named(none_of_them);
        let name = format!("referenced {}", self.verifier.spec.resources[ridx].name);
        let own = self.new_slot(ridx, &name, SlotKind::Reference(id.clone()));
        if !matches!(none_of_them, BoolExpr::True) {
            self.slots[own].introduced_by = Some(none_of_them.clone());
        }
        options.push((own, none_of_them));
        let h = self.add_handle(ridx, options);
        self.reference_handles.push((ridx, id, h));
        h
    }

    fn certain_handle(&mut self, slot: usize) -> usize {
        let ridx = self.slots[slot].ridx;
        self.add_handle(ridx, vec![(slot, BoolExpr::True)])
    }

    fn add_handle(&mut self, ridx: usize, options: Vec<(usize, BoolExpr)>) -> usize {
        self.handles.push(Handle { ridx, options, id: None });
        self.handles.len() - 1
    }

    /// A handle that is certainly `slot` (cached), for evaluating rules on the row.
    fn slot_view(&mut self, slot: usize) -> usize {
        if let Some(&h) = self.slot_views.get(&slot) {
            return h;
        }
        let h = self.certain_handle(slot);
        self.slot_views.insert(slot, h);
        h
    }

    /// A new row: its pre-state satisfies the rules. An existing row's current values are its
    /// pre-state as changed by type-wide changes so far; a created row starts in the initial
    /// state (and only exists once the `create` runs).
    fn new_slot(&mut self, ridx: usize, name: &str, kind: SlotKind) -> usize {
        let (id, by_reference) = match &kind {
            SlotKind::Reference(id) => (id.clone(), true),
            _ => {
                self.next_label[ridx] += 1;
                (LinExpr::constant(self.next_label[ridx] - 1), false)
            }
        };
        let pre = self.fresh_values(ridx);
        let stamp = self.new_stamp();
        let idx = self.slots.len();
        // Labels are distinct from each other; references carry arbitrary ids.
        if !by_reference {
            for other in self.slots_of_type(ridx).into_iter().filter(|&s| self.slots[s].by_reference) {
                self.store.constrain(BoolExpr::neq_lin(&self.slots[other].id, &id));
            }
        }
        self.slots.push(RowSlot {
            ridx,
            name: name.to_string(),
            id,
            pre: pre.clone(),
            cur: pre.clone(),
            stamp,
            created: matches!(kind, SlotKind::Created | SlotKind::CreatedByCall),
            by_reference,
            pre_fully_assumed: false,
            skipped_rules: None,
            bound_by_rules: !self.assumption_chain.is_empty(),
            initial: (pre, stamp),
            last_writes: Vec::new(),
            handle_written: Vec::new(),
            flow_written: Vec::new(),
            may_break_rules: false,
            facts: Vec::new(),
            known_constants: Vec::new(),
            took_over: None,
            introduced_by: None,
        });
        match kind {
            // Created rows do not exist before the `create` runs: omitted fields are unconstrained
            // arbitrary values and must NOT inherit pre-state invariant assumptions (`F-04`).
            SlotKind::Created => {
                let initial_state = self.verifier.spec.resources[ridx].initial_state_idx;
                let slot = &mut self.slots[idx];
                if let Some(initial) = initial_state {
                    slot.cur.state = Some(LinExpr::constant(initial as i64));
                }
                slot.cur.alive = BoolExpr::False;
            }
            // Arbitrary values, constrained by the caller (`bind_call_created_row`).
            SlotKind::CreatedByCall => self.slots[idx].cur.alive = BoolExpr::False,
            SlotKind::Existing => {
                self.assume_rules_on_pre(idx);
                self.apply_type_wide_changes(idx);
            }
            SlotKind::Reference(_) => {
                // A copy of an earlier reference row has that row's values (see
                // `bind_reference`): at the window start, and now (the earlier copy may have
                // been written since).
                let cells = self.slots[idx].pre.cells();
                self.link_to_earlier_copies(idx, &cells, true);
                self.assume_rules_on_pre(idx);
                self.apply_type_wide_changes(idx);
                self.match_earlier_copies_now(idx);
            }
        }
        let slot = &mut self.slots[idx];
        slot.initial = (slot.cur.clone(), slot.stamp);
        idx
    }

    /// Replays the type-wide changes made so far on a newly bound row no handle denoted.
    fn apply_type_wide_changes(&mut self, slot: usize) {
        let ridx = self.slots[slot].ridx;
        let mut havocked = false;
        let mut own_cells = Vec::new();
        for change_idx in 0..self.type_wide_changes.len() {
            match &self.type_wide_changes[change_idx] {
                TypeWideChange::Havoc { ridx: t, cells, guard } if *t == ridx => {
                    let (cells, guard) = (cells.clone(), guard.clone());
                    self.pending.note_change_without_step(slot, !cells.contains(&Cell::Alive));
                    for cell in cells {
                        let Some(old) = self.slots[slot].cur.get(cell) else { continue };
                        let unknown = self.unknown_value(ridx, cell, &old);
                        let merged = self.store.ite(&guard, unknown, old);
                        self.slots[slot].cur.set(cell, merged);
                        own_cells.push(cell);
                    }
                    havocked = true;
                }
                TypeWideChange::Kill { ridx: t, key, guard } if *t == ridx => {
                    let (key, guard) = (key.clone(), guard.clone());
                    let matches_key = self.static_application(StaticFn::KeyDelete(ridx), vec![self.slots[slot].id.clone(), key]);
                    let deleted = BoolExpr::and(vec![guard, matches_key]);
                    let alive = BoolExpr::and(vec![self.slots[slot].cur.alive.clone(), BoolExpr::not(deleted)]);
                    self.slots[slot].cur.alive = self.store.named(alive);
                }
                _ => {}
            }
        }
        if havocked {
            // Valid before (pre-state) and every change preserves the row-local rules.
            self.assume_row_local_rules(slot, &BoolExpr::True);
        }
        // Valid at the window start, and if no statement of the flow changed what its rules
        // read since, only havocs trusted to keep them did: valid before each of them, so
        // valid after (see `begin_havoc`). The reference-following rules a havoc may have changed are assumed
        // again (the row-local ones just were, and the others still hold on the pre-state).
        let s = &self.slots[slot];
        if self.hypotheses.is_none()
            || !s.pre_fully_assumed
            || s.created
            || s.bound_by_rules
            || self.flow_may_have_broken(ridx)
            || self.window_distrusted.iter().any(|&r| self.rules[r].ridx == ridx)
        {
            return;
        }
        let rules = self.rules;
        let changed: Vec<usize> = (0..rules.len())
            .filter(|&r| rules[r].ridx == ridx && !rules[r].row_local)
            .filter(|&r| {
                let rule = &rules[r];
                self.window_havocs.iter().any(|&(t, c)| {
                    rule.reads(t, c) && (t != ridx || rule.foreign_types.contains(&ridx) || own_cells.contains(&c))
                })
            })
            .collect();
        if changed.is_empty() {
            return;
        }
        let holds = self.rules_hold_now(slot, &changed);
        let alive = self.slots[slot].cur.alive.clone();
        self.store.constrain(BoolExpr::implies(alive, holds));
    }

    /// An unknown value for a cell (a state stays one of the type's states).
    fn unknown_value(&mut self, ridx: usize, cell: Cell, like: &Val) -> Val {
        let states = self.verifier.spec.resources[ridx].states.len();
        match cell {
            Cell::State if states > 0 => Val::Int(self.store.fresh_in_range(states)),
            _ => self.store.fresh_like(like),
        }
    }

    fn fresh_values(&mut self, ridx: usize) -> RowValues {
        let res = &self.verifier.spec.resources[ridx];
        let n_states = res.states.len();
        let field_types: Vec<ValueType> = res.fields.iter().map(|f| f.ty.clone()).collect();
        let state = (n_states > 0).then(|| self.store.fresh_in_range(n_states));
        let fields = field_types.iter().map(|ty| self.fresh_value(ty)).collect();
        RowValues { state, fields, alive: BoolExpr::True }
    }

    /// Rows are valid at the start of their transaction window: assume every rule of the type
    /// on the pre-state values. Row-local rules are cheap (they bind no further rows) and
    /// always assumed: a row without them could be blamed for a violation it started with.
    /// Rules that follow references bind the rows they reach, whose rules bind more rows, so
    /// they are only assumed as far as `MAX_ASSUMPTION_DEPTH` allows; a rule check on a row beyond it
    /// assumes the checked rule first (`assume_checked_rule_on_pre`).
    fn assume_rules_on_pre(&mut self, slot: usize) {
        let ridx = self.slots[slot].ridx;
        let mut follow_references = self.assumption_chain.len() < MAX_ASSUMPTION_DEPTH;
        let reads_references = self.rules.iter().any(|r| r.ridx == ridx && !r.row_local);
        let mut cut = false;
        if !follow_references && reads_references && !self.assumption_chain.contains(&ridx) {
            // Binding rows here can take long: stop when the job's time is up.
            if self.may_assume_deep_row() {
                follow_references = true;
            } else {
                cut = true;
                self.assumptions_cut = true;
            }
        }
        self.assume_rules_on_pre_where(slot, |rule| rule.row_local || follow_references);
        self.slots[slot].pre_fully_assumed = follow_references;
        self.slots[slot].skipped_rules = cut.then_some(SkippedRules::Cut);
    }

    /// After a rebase, for a row only a rule assumption bound, once the rebase has bound
    /// `MAX_REBASE_BOUND_ROWS`: its new pre-state values satisfy the row-local rules now, the
    /// reference-following ones once the flow reads the row or an answer involves it
    /// (`SkippedRules::Deferred`). The flow has no handle on such a row; assuming its rules at
    /// once would bind new rows for every reference, with quadratically many links between
    /// copies.
    fn defer_reference_rules(&mut self, slot: usize) {
        let ridx = self.slots[slot].ridx;
        self.assume_rules_on_pre_where(slot, |rule| rule.row_local);
        let reads_references = self.rules.iter().any(|r| r.ridx == ridx && !r.row_local);
        self.slots[slot].pre_fully_assumed = !reads_references;
        self.slots[slot].skipped_rules = reads_references.then_some(SkippedRules::Deferred);
    }

    /// May one more row beyond `MAX_ASSUMPTION_DEPTH` have its reference-following rules
    /// assumed? Counts the row if so.
    fn may_assume_deep_row(&mut self) -> bool {
        if cancellation::should_stop() {
            return false;
        }
        if self.deep_assumed_rows < MAX_DEEP_ASSUMED_ROWS {
            self.deep_assumed_rows += 1;
            true
        } else if self.confirmation_rows_left > 0 {
            self.confirmation_rows_left -= 1;
            true
        } else {
            false
        }
    }

    /// A question was answered `first`; for a SAT answer the model is a finding (a rule
    /// violation, a non-idempotent write) or proves something reachable. It may rely on rows
    /// whose reference-following rules were skipped (`skipped_rules`): values no valid state
    /// has. So while the answer is SAT and depends on such rows, their rules are assumed
    /// (binding the rows those reach; cut rows count against `MAX_CONFIRMATION_ROWS`) and the
    /// question asked again. Returns the answer, and whether it is `Unknown` because the rows
    /// ran out (no finding is reported then: it may be one no valid state allows). Inside a
    /// rule check, deferred rows the check did not bind are only listed (see
    /// `slots_before_check`): the answer is then `Unknown`, to be asked again.
    fn confirm_finding(&mut self, assumptions_len: usize, goals: &[BoolExpr], shown: &[&Val], first: SatResult) -> (SatResult, bool) {
        self.confirm_answer(assumptions_len, goals, shown, first, true)
    }

    /// `confirm_finding`, also under the rules of cut rows only if `cut_rows_too`.
    fn confirm_answer(
        &mut self,
        assumptions_len: usize,
        goals: &[BoolExpr],
        shown: &[&Val],
        first: SatResult,
        cut_rows_too: bool,
    ) -> (SatResult, bool) {
        let mut answer = first;
        self.confirmation_rows_left = MAX_CONFIRMATION_ROWS;
        let mut gave_up = false;
        while matches!(answer, SatResult::Sat(_)) {
            let mut involved = self.rows_with_skipped_rules_involved(assumptions_len, goals, shown);
            involved.retain(|&slot| cut_rows_too || self.slots[slot].skipped_rules != Some(SkippedRules::Cut));
            if involved.is_empty() {
                break;
            }
            let before_check = self.slots_before_check.unwrap_or(0);
            let (outside, inside): (Vec<usize>, Vec<usize>) = involved
                .into_iter()
                .partition(|&slot| slot < before_check && self.slots[slot].skipped_rules == Some(SkippedRules::Deferred));
            if !outside.is_empty() {
                self.deferred_rows_needed = outside;
                answer = SatResult::Unknown;
                break;
            }
            for slot in inside {
                let skipped = self.slots[slot].skipped_rules.expect("involved rows skipped rules");
                // A deferred row's rules were only put off: no cap applies to them.
                if skipped == SkippedRules::Deferred || self.may_assume_deep_row() {
                    self.assume_reference_rules_on_pre(slot);
                    self.confirmed_rows.push((slot, skipped));
                } else {
                    gave_up = true;
                }
            }
            if gave_up {
                answer = SatResult::Unknown;
                break;
            }
            answer = self.store.query_mentioning(&self.assumptions[..assumptions_len], goals, shown);
        }
        self.confirmation_rows_left = 0;
        (answer, gave_up)
    }

    /// The rows with skipped rules (`skipped_rules`) whose values the question
    /// depends on through stored formulas (`reached_without_links`). The rules of any other
    /// row cannot change the answer: either the question does not involve the row at all, or
    /// only as a possible copy of a row it reaches (through links), and that row's own rules
    /// say the same about the same values.
    fn rows_with_skipped_rules_involved(&self, assumptions_len: usize, goals: &[BoolExpr], shown: &[&Val]) -> Vec<usize> {
        if !self.slots.iter().any(|s| s.skipped_rules.is_some()) {
            return Vec::new();
        }
        let question: Vec<&BoolExpr> = self.assumptions[..assumptions_len].iter().chain(goals).collect();
        let reached = self.store.reached_without_links(&question, shown);
        (0..self.slots.len())
            .filter(|&slot| self.slots[slot].skipped_rules.is_some())
            .filter(|&slot| {
                let pre = &self.slots[slot].pre;
                let values: Vec<Val> = pre.cells().into_iter().filter_map(|c| pre.get(c)).collect();
                ConstraintStore::mentions_any(&reached, &values.iter().collect::<Vec<_>>())
            })
            .collect()
    }

    /// Assumes the rules of the slot's type that `which` selects on its pre-state.
    fn assume_rules_on_pre_where(&mut self, slot: usize, which: impl Fn(&InvariantRule) -> bool) {
        let rules = self.rules;
        let ridx = self.slots[slot].ridx;
        self.assumption_chain.push(ridx);
        for rule in rules.iter().filter(|r| r.ridx == ridx && which(r)) {
            let holds = self.rule_holds_on(rule, slot, true);
            self.store.constrain(holds);
        }
        self.assumption_chain.pop();
    }

    /// The flow reads a row bound too deep for its reference-following rules to be assumed
    /// (`a.b.c.d.v`, three references from the parameter `a`): assume them now, as if the row
    /// were a parameter. Otherwise the read could see values no valid state has: a dead branch
    /// or liveness trap would look reachable, and a copied value could look like a violation.
    /// Reads made while assuming rules do not count (each assumption reaches further rows, and
    /// rules that follow their own type's references would never stop).
    fn assume_rules_on_rows_read(&mut self, handle: usize) {
        let slots: Vec<usize> = self.handles[handle].options.iter().map(|(slot, _)| *slot).collect();
        for slot in slots {
            let s = &self.slots[slot];
            if s.pre_fully_assumed || s.created {
                continue;
            }
            self.assume_reference_rules_on_pre(slot);
        }
    }

    /// Assumes the reference-following rules on the slot's pre-state, as if it were a
    /// parameter (the row-local ones are already assumed).
    fn assume_reference_rules_on_pre(&mut self, slot: usize) {
        self.slots[slot].pre_fully_assumed = true;
        self.slots[slot].skipped_rules = None;
        let chain = std::mem::take(&mut self.assumption_chain);
        self.assume_rules_on_pre_where(slot, |rule| !rule.row_local);
        self.assumption_chain = chain;
    }

    /// Before checking `rule` on `slot`: the row's pre-state satisfies the rule, even if the
    /// row was bound too deep for its reference-following rules to be assumed. Without this
    /// the check could report a row that broke the rule before the flow ran.
    fn assume_checked_rule_on_pre(&mut self, rule: &InvariantRule, slot: usize) {
        let s = &self.slots[slot];
        if rule.row_local || s.pre_fully_assumed || s.created {
            return;
        }
        let holds = self.rule_holds_on(rule, slot, true);
        self.store.constrain(holds);
    }

    /// `when && alive -> rules(row)` for the rules that only read the row itself.
    fn assume_row_local_rules(&mut self, slot: usize, when: &BoolExpr) {
        let holds = self.row_local_rules_hold(slot);
        let alive = self.slots[slot].cur.alive.clone();
        self.store.constrain(BoolExpr::implies(BoolExpr::and(vec![when.clone(), alive]), holds));
    }

    /// The listed rules (of the slot's type) on its current values. Rows they bind are bound
    /// by rule assumptions.
    fn rules_hold_now(&mut self, slot: usize, which: &[usize]) -> BoolExpr {
        let rules = self.rules;
        self.assumption_chain.push(self.slots[slot].ridx);
        let holds = which.iter().map(|&r| self.rule_holds_on(&rules[r], slot, false)).collect();
        self.assumption_chain.pop();
        BoolExpr::and(holds)
    }

    fn row_local_rules_hold(&mut self, slot: usize) -> BoolExpr {
        let rules = self.rules;
        let ridx = self.slots[slot].ridx;
        let mut holds = Vec::new();
        for rule in rules.iter().filter(|r| r.ridx == ridx && r.row_local) {
            holds.push(self.rule_holds_on(rule, slot, false));
        }
        BoolExpr::and(holds)
    }

    fn rule_holds_on(&mut self, rule: &InvariantRule, slot: usize, on_pre_state: bool) -> BoolExpr {
        let view = self.slot_view(slot);
        let saved = (self.reading_pre_state, self.tracking_reads, self.focus.take());
        self.reading_pre_state = on_pre_state;
        self.tracking_reads = false;
        self.bindings.push((rule.var.clone(), Binding::Row(view)));
        let holds = self.eval(&rule.body).into_bool();
        self.bindings.pop();
        (self.reading_pre_state, self.tracking_reads, self.focus) = saved;
        holds
    }

    /* ---- Rule checks ---- */

    /// Checks the rules on every row changed since the last commit point; rules reading other
    /// rows through references are checked on every row of their type and on one row no
    /// handle denotes, when a type they read changed.
    fn check_pending_rules(&mut self, checkpoint: Checkpoint, guard: &BoolExpr, loc: SrcLoc) {
        if !self.loop_breaks_found.is_empty() {
            return;
        }
        let pending = self.pending.clone();
        let rules = self.rules;
        let mut step_proofs = HashMap::new();
        let mut unproven: Vec<(usize, Option<usize>)> = Vec::new();
        for (rule_idx, rule) in rules.iter().enumerate() {
            let candidates = if rule.row_local {
                let mut dirty = Vec::new();
                for &(slot, cell) in &pending.dirty_cells {
                    if self.slots[slot].ridx == rule.ridx && rule.reads(rule.ridx, cell) {
                        push_unique(&mut dirty, slot);
                    }
                }
                dirty
            } else if pending.changed_cells.iter().any(|&(t, cell)| rule.reads(t, cell)) {
                // Rows no handle denotes only change through callees and loops (type-wide).
                if !self.locally_checkable(rule_idx) || pending.type_havocs.contains(&rule.ridx) {
                    unproven.push((rule_idx, None));
                }
                self.slots_of_type(rule.ridx)
            } else {
                Vec::new()
            };
            for slot in candidates {
                if !self.proven_by_steps(rule_idx, slot, &mut step_proofs) {
                    unproven.push((rule_idx, Some(slot)));
                }
            }
        }
        // First every check among distinct rows (cheap, and finds most violations), then the
        // exact checks that are still open. One write through a handle that may be any of many
        // rows leaves each of them to be checked, all blamed on that write: once one of them is
        // shown to break the rule there, the others could only report that rule broken at that
        // write again, so they are skipped, above all their exact checks (searching every
        // aliasing).
        let mut violated: Vec<(usize, SrcLoc)> = Vec::new();
        let mut open = Vec::new();
        for &(rule_idx, slot) in &unproven {
            let key = (rule_idx, self.blamed_location(rule_idx, slot, checkpoint, loc));
            if violated.contains(&key) {
                self.note_may_break_rules(slot);
                continue;
            }
            match self.check_rule_on(rule_idx, slot, checkpoint, guard, loc, CheckMode::DistinctRowsFirst) {
                Some(finding_key) => {
                    violated.push(finding_key);
                    self.note_may_break_rules(slot);
                }
                None => open.push((rule_idx, slot)),
            }
        }
        for (rule_idx, slot) in open {
            let key = (rule_idx, self.blamed_location(rule_idx, slot, checkpoint, loc));
            let checks_before = self.rule_checks.len();
            if !violated.contains(&key) {
                self.check_rule_on(rule_idx, slot, checkpoint, guard, loc, CheckMode::Exact);
            }
            let proven = self.rule_checks.len() > checks_before
                && self.rule_checks.last().is_some_and(|check| matches!(check.result, SatResult::Unsat));
            if !proven {
                self.note_may_break_rules(slot);
            }
        }
    }

    /// The row may break a rule from this checkpoint on (a check found or could not exclude
    /// a violation): until the next rebase, its later changes cannot be proven write by write
    /// (`proven_by_steps` assumes rows valid at the last checkpoint). Without this a loop or
    /// callee havoc after a commit that broke one rule could not be seen to break another.
    fn note_may_break_rules(&mut self, slot: Option<usize>) {
        if let Some(slot) = slot {
            self.slots[slot].may_break_rules = true;
        }
    }

    /// Where a violation of the rule on `slot` is reported: the last write to a cell of the row
    /// the rule reads, or (for a row changed through what it references) the flow's last write
    /// before this commit.
    fn blamed_location(&self, rule_idx: usize, slot: Option<usize>, checkpoint: Checkpoint, loc: SrcLoc) -> SrcLoc {
        let own_write = slot.and_then(|s| self.last_relevant_write(&self.rules[rule_idx], s));
        match checkpoint {
            Checkpoint::Commit => own_write.or(self.pending.last_write).unwrap_or(loc),
            Checkpoint::LoopIteration => loc,
        }
    }

    /// One rule check on `slot`, or on a new row distinct from every slot when `None`. Everything
    /// allocated meanwhile is rolled back afterwards. With `DistinctRowsFirst`, an outcome only
    /// the exact question could decide is left open (`None`, nothing recorded); a recorded
    /// violation returns `(rule, blamed location)`.
    fn check_rule_on(
        &mut self,
        rule_idx: usize,
        slot: Option<usize>,
        checkpoint: Checkpoint,
        guard: &BoolExpr,
        loc: SrcLoc,
        mode: CheckMode,
    ) -> Option<(usize, SrcLoc)> {
        loop {
            self.slots_before_check = Some(self.slots.len());
            let outcome = self.check_rule_on_once(rule_idx, slot, checkpoint, guard, loc, mode);
            self.slots_before_check = None;
            let needed = std::mem::take(&mut self.deferred_rows_needed);
            if needed.is_empty() {
                return outcome;
            }
            // The check was abandoned: assume the deferred rules it needs for good, then redo it.
            for slot in needed {
                if self.slots[slot].skipped_rules == Some(SkippedRules::Deferred) {
                    self.assume_reference_rules_on_pre(slot);
                }
            }
        }
    }

    /// `check_rule_on`, abandoned (rolled back, nothing recorded, `None`) when confirming an
    /// answer needs deferred rules of rows bound before the check (`deferred_rows_needed`).
    fn check_rule_on_once(
        &mut self,
        rule_idx: usize,
        slot: Option<usize>,
        checkpoint: Checkpoint,
        guard: &BoolExpr,
        loc: SrcLoc,
        mode: CheckMode,
    ) -> Option<(usize, SrcLoc)> {
        let rule = &self.rules[rule_idx];
        let mark = self.mark();
        let unstepped_before = self.pending.changed_without_step.len();
        let checked = match slot {
            Some(s) => s,
            None => {
                let name = format!("some {}", self.verifier.spec.resources[rule.ridx].name);
                self.new_slot(rule.ridx, &name, SlotKind::Existing)
            }
        };
        self.assume_checked_rule_on_pre(rule, checked);
        let holds = self.rule_holds_on(rule, checked, false);
        let s = &self.slots[checked];
        // A phantom slot (see `introduced_by`) is no row: only a row of its own can break a rule.
        let exists = s.introduced_by.clone().unwrap_or(BoolExpr::True);
        let goal = BoolExpr::and(vec![guard.clone(), exists, s.cur.alive.clone(), BoolExpr::not(holds)]);
        // Most violations need no aliasing: look for one among distinct rows first, a much
        // easier search (a model of the narrowed question is a model of the question).
        let decided = match mode {
            CheckMode::DistinctRowsFirst => {
                // Narrowest first: distinct rows with pinned reference ids, then distinct rows
                // whose references may still point at each other's rows (`t.src == b`).
                let (pinned, distinct) = self.distinct_rows_goals();
                let nothing_to_narrow = pinned.is_empty();
                let mut decided = None;
                for narrowing in [pinned, distinct] {
                    if decided.is_some() || narrowing.is_empty() || !self.deferred_rows_needed.is_empty() {
                        continue;
                    }
                    let mut narrowed = narrowing;
                    narrowed.push(goal.clone());
                    // Only a confirmed violation decides: a narrowed question that is not
                    // satisfiable says nothing about the exact one.
                    if let answer @ SatResult::Sat(_) = self.store.query(&self.assumptions, &narrowed) {
                        if let (confirmed @ SatResult::Sat(_), _) = self.confirm_finding(self.assumptions.len(), &narrowed, &[], answer) {
                            decided = Some((narrowed, confirmed, false));
                        }
                    }
                }
                if nothing_to_narrow && self.deferred_rows_needed.is_empty() {
                    // Nothing to narrow: the question is the exact one.
                    decided = Some(self.exact_rule_check(&goal));
                }
                decided
            }
            CheckMode::Exact => Some(self.exact_rule_check(&goal)),
        };
        let abandoned = !self.deferred_rows_needed.is_empty();
        let Some((goals, result, rules_cut)) = decided.filter(|_| !abandoned) else {
            self.rollback(mark);
            self.pending.changed_without_step.truncate(unstepped_before);
            return None;
        };
        let (result, rules_cut) = match result {
            SatResult::Sat(m) => {
                // The question may not need every cell of the row: ask again, keeping what
                // defines them, so the counterexample shows the values the flow computed.
                let s = &self.slots[checked];
                let shown: Vec<Val> =
                    s.pre.cells().into_iter().flat_map(|c| [s.pre.get(c), s.cur.get(c)]).flatten().collect();
                let shown: Vec<&Val> = shown.iter().collect();
                // The values shown may involve further rows whose rules were cut: confirmed too.
                match self.query_finding(self.assumptions.len(), &goals, &shown) {
                    (SatResult::Unknown, false) => (SatResult::Sat(m), false),
                    confirmed => confirmed,
                }
            }
            other => (other, rules_cut),
        };
        if !self.deferred_rows_needed.is_empty() {
            self.rollback(mark);
            self.pending.changed_without_step.truncate(unstepped_before);
            return None;
        }
        let loc = self.blamed_location(rule_idx, slot, checkpoint, loc);
        let s = &self.slots[checked];
        let violation = matches!(result, SatResult::Sat(_)).then_some((rule_idx, loc));
        self.rule_checks.push(RuleCheck {
            rule: rule_idx,
            checkpoint,
            loc,
            result,
            ridx: s.ridx,
            row_name: s.name.clone(),
            created: s.created,
            rules_cut,
            before: s.pre.clone(),
            after: s.cur.clone(),
        });
        self.rollback(mark);
        self.pending.changed_without_step.truncate(unstepped_before);
        violation
    }

    /// The exact question of a rule check (`goal`: the rule is broken), its answer confirmed
    /// (`confirm_finding`): `(goals, answer, undecided for want of rows)`.
    fn exact_rule_check(&mut self, goal: &BoolExpr) -> (Vec<BoolExpr>, SatResult, bool) {
        let goals = vec![goal.clone()];
        let answer = self.store.query(&self.assumptions, &goals);
        let (answer, rules_cut) = self.confirm_finding(self.assumptions.len(), &goals, &[], answer);
        (goals, answer, rules_cut)
    }

    /// "Every row is a row of its own": each handle that may alias earlier rows chose its own
    /// row, and every reference value is a distinct id far from the rows' labels. Ids are
    /// only ever compared for equality, so distinct ids can as well be these constants; pinned,
    /// the solver need not search orders among them (it decides `x != y` as `x < y or x > y`,
    /// and a few dozen such pairs exhaust its budget).
    ///
    /// Returns `(with pinned ids, without)`; the second is empty when it adds nothing.
    fn distinct_rows_goals(&self) -> (Vec<BoolExpr>, Vec<BoolExpr>) {
        /// Far above the labels (small counts) and below the system actors (negative).
        const DISTINCT_ID_BASE: i64 = 1 << 40;
        let mut goals = self.distinct_rows.clone();
        let mut pinned: Vec<&LinExpr> = Vec::new();
        for (_, id, _) in &self.reference_handles {
            let single_variable = matches!(id.terms[..], [(_, 1)]) && id.constant == 0;
            if single_variable && !pinned.contains(&id) {
                let value = LinExpr::constant(DISTINCT_ID_BASE + pinned.len() as i64);
                goals.push(BoolExpr::eq_lin(id, &value));
                pinned.push(id);
            }
        }
        let unpinned = if pinned.is_empty() { Vec::new() } else { self.distinct_rows.clone() };
        (goals, unpinned)
    }

    /// The location of the most recent write, since the last commit point, to a cell of `slot`
    /// that `rule` reads.
    fn last_relevant_write(&self, rule: &InvariantRule, slot: usize) -> Option<SrcLoc> {
        let ridx = self.slots[slot].ridx;
        let dirty = |cell: Cell| self.pending.dirty_cells.contains(&(slot, cell));
        self.slots[slot]
            .last_writes
            .iter()
            .rev()
            .find(|&&(cell, _)| rule.reads(ridx, cell) && dirty(cell))
            .map(|&(_, loc)| loc)
    }

    fn mark(&self) -> ExecMark {
        ExecMark {
            cache_log: self.cache_log.len(),
            slots: self.slots.len(),
            handles: self.handles.len(),
            store: self.store.mark(),
            static_applications: self.static_applications.len(),
            quantifier_values: self.quantifier_values.len(),
            reference_handles: self.reference_handles.len(),
            confirmed_rows: self.confirmed_rows.len(),
        }
    }

    fn rollback(&mut self, mark: ExecMark) {
        self.slots.truncate(mark.slots);
        self.handles.truncate(mark.handles);
        self.store.rollback(mark.store);
        self.static_applications.truncate(mark.static_applications);
        self.quantifier_values.truncate(mark.quantifier_values);
        self.reference_handles.truncate(mark.reference_handles);
        self.slot_views.retain(|&s, &mut h| s < mark.slots && h < mark.handles);
        // Their rules were assumed by formulas the store just dropped.
        for (slot, skipped) in self.confirmed_rows.drain(mark.confirmed_rows..) {
            if let Some(s) = self.slots.get_mut(slot) {
                s.pre_fully_assumed = false;
                s.skipped_rules = Some(skipped);
            }
        }
        // Values defined after the mark lost their definitions with the store rollback, even on
        // handles that existed before it: using them again would read unconstrained variables.
        for entry in self.cache_log.drain(mark.cache_log..) {
            match entry {
                CachedDefinition::Read(key) => {
                    self.read_cache.remove(&key);
                }
                CachedDefinition::HandleId(h) => {
                    if let Some(handle) = self.handles.get_mut(h) {
                        handle.id = None;
                    }
                }
                CachedDefinition::SameReferenceId(pair) => {
                    self.same_reference_ids.remove(&pair);
                }
            }
        }
    }

    /* ---- Reads ---- */

    /// The value of `cell` on the handle's row (current or pre-state values).
    fn read_cell(&mut self, handle: usize, cell: Cell) -> Option<Val> {
        if self.tracking_reads {
            self.observed_since_rebase = true;
            self.assume_rules_on_rows_read(handle);
        }
        if let Some(handles) = &mut self.handles_read {
            push_unique(handles, handle);
        }
        let pre = self.reading_pre_state;
        let values_of = |slot: &RowSlot| if pre { slot.pre.get(cell) } else { slot.cur.get(cell) };
        if let Some((focused, slot)) = self.focus {
            if focused == handle {
                return values_of(&self.slots[slot]);
            }
        }
        let options = &self.handles[handle].options;
        if options.len() == 1 {
            return values_of(&self.slots[options[0].0]);
        }
        let candidates: Vec<(BoolExpr, Val)> =
            options.iter().filter_map(|(s, chosen)| Some((chosen.clone(), values_of(&self.slots[*s])?))).collect();
        let key = (handle, cell);
        if let Some((cached_values, value)) = self.read_cache.get(&key) {
            let unchanged = cached_values.len() == candidates.len()
                && cached_values.iter().zip(&candidates).all(|(a, (_, b))| same_val(a, b));
            if unchanged {
                return Some(value.clone());
            }
        }
        let value = self.store.fresh_like(&candidates.first()?.1);
        let formula =
            BoolExpr::and(candidates.iter().map(|(chosen, v)| BoolExpr::implies(chosen.clone(), val_equal(&value, v))).collect());
        self.store.define(&[&value], formula);
        let values = candidates.into_iter().map(|(_, v)| v).collect();
        self.read_cache.insert(key, (values, value.clone()));
        self.cache_log.push(CachedDefinition::Read(key));
        Some(value)
    }

    /// The id of the handle's row.
    fn handle_id(&mut self, handle: usize) -> LinExpr {
        if let Some(id) = &self.handles[handle].id {
            return id.clone();
        }
        let options = self.handles[handle].options.clone();
        let id = if options.len() == 1 {
            self.slots[options[0].0].id.clone()
        } else {
            let id = self.store.fresh_int();
            let formula = BoolExpr::and(
                options
                    .iter()
                    .map(|(s, chosen)| BoolExpr::implies(chosen.clone(), BoolExpr::eq_lin(&id, &self.slots[*s].id)))
                    .collect(),
            );
            self.store.define(&[&Val::Int(id.clone())], formula);
            id
        };
        self.handles[handle].id = Some(id.clone());
        self.cache_log.push(CachedDefinition::HandleId(handle));
        id
    }

    /// "Both handles denote the same row".
    fn same_row(&mut self, a: usize, b: usize) -> BoolExpr {
        if a == b {
            return BoolExpr::True;
        }
        let mut cases = Vec::new();
        for (sa, ca) in self.handles[a].options.clone() {
            for (sb, cb) in self.handles[b].options.clone() {
                if sa == sb {
                    cases.push(BoolExpr::and(vec![ca.clone(), cb.clone()]));
                } else if self.possible_copies(sa).contains(&sb) {
                    // Two copies of one row (see `bind_reference`).
                    let same = self.same_reference_id(sa, sb);
                    cases.push(BoolExpr::and(vec![ca.clone(), cb.clone(), same]));
                }
            }
        }
        BoolExpr::or(cases)
    }

    fn fresh_value(&mut self, ty: &ValueType) -> Val {
        match ty {
            ValueType::Bool => Val::Bool(self.store.fresh_bool()),
            _ => Val::Int(self.store.fresh_int()),
        }
    }

    fn lookup(&self, name: &str) -> Option<&Binding> {
        self.bindings.iter().rev().find(|(n, _)| n == name).map(|(_, b)| b)
    }

    fn lookup_row(&self, name: &str) -> Option<usize> {
        match self.lookup(name) {
            Some(Binding::Row(r)) => Some(*r),
            _ => None,
        }
    }

    fn resource_idx(&self, res_name: &str) -> Option<usize> {
        self.verifier.spec.resources.iter().position(|r| r.name == res_name)
    }

    fn call_return_type(&self, callee: &str) -> ValueType {
        self.verifier
            .spec
            .actions
            .iter()
            .find(|a| a.name == callee)
            .and_then(|a| a.return_type.clone())
            .unwrap_or(ValueType::Int)
    }

    /* ---- Expressions ---- */

    fn eval(&mut self, e: &Expr) -> Val {
        match &e.kind {
            ExprKind::IntLit(n) => Val::Int(LinExpr::constant(*n)),
            ExprKind::BoolLit(b) => Val::Bool(if *b { BoolExpr::True } else { BoolExpr::False }),
            ExprKind::Ident { name, state_val_idx, system_idx, .. } => {
                if let Some(s) = state_val_idx {
                    return Val::Int(LinExpr::constant(*s as i64));
                }
                if let Some(sys) = system_idx {
                    return Val::Int(LinExpr::constant(system_actor_value(*sys)));
                }
                match self.lookup(name).cloned() {
                    Some(Binding::Row(h)) => Val::Int(self.handle_id(h)),
                    Some(Binding::Scalar(v)) => v,
                    None => self.fresh_value(&e.ty),
                }
            }
            ExprKind::Field { target, field_idx, res_idx, .. } => {
                let Some(handle) = self.target_handle(target, *res_idx) else { return self.fresh_value(&e.ty) };
                self.read_cell(handle, Cell::of_field(*field_idx)).unwrap_or_else(|| self.fresh_value(&e.ty))
            }
            ExprKind::RelCall { arg0, arg1, rel_idx: Some(rel), .. } => {
                let args = vec![self.eval(arg0).into_int(), self.eval(arg1).into_int()];
                Val::Bool(self.static_application(StaticFn::Relation(*rel), args))
            }
            ExprKind::InGroup { actor, group_idx: Some(group), .. } => {
                let args = vec![self.eval(actor).into_int()];
                Val::Bool(self.static_application(StaticFn::Group(*group), args))
            }
            ExprKind::RelCall { .. } | ExprKind::InGroup { .. } => Val::Bool(self.store.fresh_bool()),
            ExprKind::Quant { .. } => Val::Bool(self.quantifier_value(e)),
            ExprKind::Unary { op, operand } => {
                let v = self.eval(operand);
                match op {
                    UnaryOp::Not => Val::Bool(BoolExpr::not(v.into_bool())),
                    UnaryOp::Neg => Val::Int(v.into_int().neg()),
                }
            }
            ExprKind::Binary { op: op @ (BinaryOp::Eq | BinaryOp::Neq), lhs, rhs } if self.row_pair(lhs, rhs).is_some() => {
                let (a, b) = self.row_pair(lhs, rhs).expect("checked");
                let same = self.same_row(a, b);
                Val::Bool(if *op == BinaryOp::Eq { same } else { BoolExpr::not(same) })
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let l = self.eval(lhs);
                let r = self.eval(rhs);
                self.eval_binary(e, *op, lhs, rhs, l, r)
            }
        }
    }

    /// `a == b` on two row names compares the rows, not their (label) ids.
    fn row_pair(&self, lhs: &Expr, rhs: &Expr) -> Option<(usize, usize)> {
        let row = |e: &Expr| match &e.kind {
            ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. } => self.lookup_row(name),
            _ => None,
        };
        let (a, b) = (row(lhs)?, row(rhs)?);
        (self.handles[a].ridx == self.handles[b].ridx).then_some((a, b))
    }

    /// The handle a field access reads: a bound row, or the row a reference value points to.
    fn target_handle(&mut self, target: &Expr, res_idx: Option<usize>) -> Option<usize> {
        if let ExprKind::Ident { name, .. } = &target.kind {
            if let Some(handle) = self.lookup_row(name) {
                return Some(handle);
            }
        }
        let ridx = res_idx?;
        let id = self.eval(target).into_int();
        Some(self.bind_reference(ridx, id))
    }

    /// A relation, group membership, or primary-key match: unknown, but the same for equal arguments.
    fn static_application(&mut self, function: StaticFn, args: Vec<LinExpr>) -> BoolExpr {
        if let Some(app) = self.static_applications.iter().find(|a| a.function == function && a.args == args) {
            return app.holds.clone();
        }
        let holds = match (function, args.as_slice()) {
            (StaticFn::Group(group), [actor]) => self.known_system_membership(group, actor),
            _ => None,
        }
        .unwrap_or_else(|| self.store.fresh_bool());
        let mut consistency = Vec::new();
        for app in self.static_applications.iter().filter(|a| a.function == function) {
            let same_args = BoolExpr::and(args.iter().zip(&app.args).map(|(x, y)| BoolExpr::eq_lin(x, y)).collect());
            consistency.push(BoolExpr::implies(same_args, iff(holds.clone(), app.holds.clone())));
        }
        for c in consistency {
            self.store.constrain(c);
        }
        self.static_applications.push(StaticApplication { function, args, holds: holds.clone() });
        holds
    }

    /// Named systems have fixed group memberships.
    fn known_system_membership(&self, group: usize, actor: &LinExpr) -> Option<BoolExpr> {
        if !actor.terms.is_empty() {
            return None;
        }
        let spec = self.verifier.spec;
        let system = usize::try_from(-1 - actor.constant).ok().filter(|&s| s < spec.systems.len())?;
        let member = spec.systems[system].group_idxs.iter().any(|&g| spec.group_closure[g][group]);
        Some(if member { BoolExpr::True } else { BoolExpr::False })
    }

    /// Quantifiers in flow conditions are not expanded, but one quantifier evaluated again with
    /// the same free values, while no cell it reads (and no row of a type it ranges over)
    /// changed, has the same (unknown) truth value.
    fn quantifier_value(&mut self, e: &Expr) -> BoolExpr {
        let mut read_cells = Vec::new();
        collect_read_cells(e, &mut read_cells);
        let mut free_names = Vec::new();
        collect_idents(e, &mut free_names);
        let mut key = format!("{}:{}:{}|g{}", e.loc.file, e.loc.line, e.loc.col, self.generation);
        for (t, cell) in read_cells {
            let epoch = self.cell_epochs.get(&(t, cell)).copied().unwrap_or(0);
            key.push_str(&format!("|{}.{:?}@{}", t, cell, epoch));
        }
        for name in free_names {
            match self.lookup(&name) {
                Some(Binding::Row(h)) => key.push_str(&format!("|{}=row{}", name, h)),
                Some(Binding::Scalar(Val::Int(v))) => key.push_str(&format!("|{}={:?}", name, v)),
                Some(Binding::Scalar(Val::Bool(v))) => key.push_str(&format!("|{}={:?}", name, v)),
                None => {}
            }
        }
        if let Some((_, value)) = self.quantifier_values.iter().find(|(k, _)| *k == key) {
            return value.clone();
        }
        let value = self.store.fresh_bool();
        self.quantifier_values.push((key, value.clone()));
        value
    }

    fn eval_binary(&mut self, e: &Expr, op: BinaryOp, lhs: &Expr, rhs: &Expr, l: Val, r: Val) -> Val {
        match op {
            BinaryOp::Add => Val::Int(l.into_int().add(&r.into_int())),
            BinaryOp::Sub => Val::Int(l.into_int().sub(&r.into_int())),
            BinaryOp::Mul => {
                let (li, ri) = (l.into_int(), r.into_int());
                if li.terms.is_empty() {
                    Val::Int(ri.scale(li.constant))
                } else if ri.terms.is_empty() {
                    Val::Int(li.scale(ri.constant))
                } else {
                    // Non-linear (rejected by sema): over-approximate with an unknown value.
                    self.saw_nonlinear = true;
                    Val::Int(self.store.fresh_int())
                }
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                let equal = match (l, r) {
                    (Val::Int(a), Val::Int(b)) => self
                        .verifier
                        .eval_projected_state_eq(e.origin_layer, lhs, rhs, &a, &b)
                        .unwrap_or_else(|| BoolExpr::eq_lin(&a, &b)),
                    (a, b) => iff(a.into_bool(), b.into_bool()),
                };
                Val::Bool(if op == BinaryOp::Eq { equal } else { BoolExpr::not(equal) })
            }
            BinaryOp::Lt => Val::Bool(BoolExpr::lt(&l.into_int(), &r.into_int())),
            BinaryOp::Le => Val::Bool(BoolExpr::le(&l.into_int(), &r.into_int())),
            BinaryOp::Gt => Val::Bool(BoolExpr::gt(&l.into_int(), &r.into_int())),
            BinaryOp::Ge => Val::Bool(BoolExpr::ge(&l.into_int(), &r.into_int())),
            BinaryOp::And => Val::Bool(BoolExpr::and(vec![l.into_bool(), r.into_bool()])),
            BinaryOp::Or => Val::Bool(BoolExpr::or(vec![l.into_bool(), r.into_bool()])),
            BinaryOp::Implies => Val::Bool(BoolExpr::implies(l.into_bool(), r.into_bool())),
        }
    }
}

/// Why a row's reference-following rules were not assumed (see `RowSlot::skipped_rules`).
/// What `begin_havoc` saw before a callee's or loop's changes, for `end_havoc`.
struct HavocStart {
    cells: Vec<(usize, Cell)>,
    trust: Option<Vec<bool>>,
    /// Per affected row: `None` if every rule held (`untouched_by_flow`), else whether its
    /// row-local rules held.
    held: Vec<(usize, Option<BoolExpr>)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SkippedRules {
    /// The run's cap on deep rows (`MAX_DEEP_ASSUMED_ROWS`) was reached.
    Cut,
    /// A rebase put them off: the row was only bound by a rule assumption (`rebase`).
    Deferred,
}

/// How `check_rule_on` asks its question.
#[derive(Clone, Copy)]
enum CheckMode {
    /// Among distinct rows first; leave the check open when only the exact question decides.
    DistinctRowsFirst,
    /// The exact question (every aliasing).
    Exact,
}

enum SlotKind {
    /// A row that existed before the flow (or a row no handle denotes).
    Existing,
    Created,
    /// A row a `call`ed action may have created (see `bind_call_created_row`).
    CreatedByCall,
    /// The row a reference value points to, when it is none of the earlier rows.
    Reference(LinExpr),
}

/// Where the flow ends (for findings at the final commit point).
fn end_loc(body: &[Stmt]) -> SrcLoc {
    body.last().map_or(SrcLoc { line: 0, col: 0, file: 0 }, |st| st.loc)
}

/// Resource types whose rows `e` reads (field targets and quantified types).
pub(super) fn collect_read_types(e: &Expr, out: &mut Vec<usize>) {
    let mut cells = Vec::new();
    collect_read_cells(e, &mut cells);
    for (t, _) in cells {
        push_unique(out, t);
    }
}

/// `(type, cell)` for every field `e` reads and `(type, Alive)` for every type it ranges over.
fn collect_read_cells(e: &Expr, out: &mut Vec<(usize, Cell)>) {
    let add = |entry: (usize, Cell), out: &mut Vec<(usize, Cell)>| {
        if !out.contains(&entry) {
            out.push(entry);
        }
    };
    match &e.kind {
        ExprKind::Field { target, res_idx, field_idx, .. } => {
            if let Some(t) = res_idx {
                add((*t, Cell::of_field(*field_idx)), out);
            }
            collect_read_cells(target, out);
        }
        ExprKind::Quant { res_idx, body, .. } => {
            if let Some(t) = res_idx {
                add((*t, Cell::Alive), out);
            }
            collect_read_cells(body, out);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_read_cells(arg0, out);
            collect_read_cells(arg1, out);
        }
        ExprKind::InGroup { actor, .. } => collect_read_cells(actor, out),
        ExprKind::Unary { operand, .. } => collect_read_cells(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_read_cells(lhs, out);
            collect_read_cells(rhs, out);
        }
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => {}
    }
}

/// Types of the fields `e` reads through something other than the variable `var` itself
/// (`var.r.f` reads type `R` through the reference `var.r`).
fn collect_reference_read_types(e: &Expr, var: &str, out: &mut Vec<usize>) {
    match &e.kind {
        ExprKind::Field { target, res_idx, .. } => {
            let through_var = matches!(&target.kind, ExprKind::Ident { name, .. } if name == var);
            if let (false, Some(t)) = (through_var, res_idx) {
                push_unique(out, *t);
            }
            collect_reference_read_types(target, var, out);
        }
        ExprKind::Quant { body, .. } => collect_reference_read_types(body, var, out),
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_reference_read_types(arg0, var, out);
            collect_reference_read_types(arg1, var, out);
        }
        ExprKind::InGroup { actor, .. } => collect_reference_read_types(actor, var, out),
        ExprKind::Unary { operand, .. } => collect_reference_read_types(operand, var, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_reference_read_types(lhs, var, out);
            collect_reference_read_types(rhs, var, out);
        }
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => {}
    }
}

/// Plain variable names in `e` (not state values or systems).
fn collect_idents(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. } => {
            if !out.contains(name) {
                out.push(name.clone());
            }
        }
        ExprKind::Field { target, .. } => collect_idents(target, out),
        ExprKind::Quant { body, .. } => collect_idents(body, out),
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_idents(arg0, out);
            collect_idents(arg1, out);
        }
        ExprKind::InGroup { actor, .. } => collect_idents(actor, out),
        ExprKind::Unary { operand, .. } => collect_idents(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_idents(lhs, out);
            collect_idents(rhs, out);
        }
        _ => {}
    }
}

fn push_unique(out: &mut Vec<usize>, item: usize) {
    if !out.contains(&item) {
        out.push(item);
    }
}

fn push_unique_pair(out: &mut Vec<(usize, Cell)>, item: (usize, Cell)) {
    if !out.contains(&item) {
        out.push(item);
    }
}

fn dedup(items: impl Iterator<Item = usize>) -> Vec<usize> {
    let mut out = Vec::new();
    for item in items {
        push_unique(&mut out, item);
    }
    out
}

/// Named systems as actor values; generic actors are unconstrained integers.
fn system_actor_value(system_idx: usize) -> i64 {
    -1 - system_idx as i64
}

pub(super) fn val_equal(a: &Val, b: &Val) -> BoolExpr {
    match (a, b) {
        (Val::Int(x), Val::Int(y)) => BoolExpr::eq_lin(x, y),
        (x, y) => iff(x.clone().into_bool(), y.clone().into_bool()),
    }
}

fn row_values_equal(a: &RowValues, b: &RowValues) -> BoolExpr {
    let mut eqs = Vec::new();
    for cell in a.cells() {
        if let (Some(va), Some(vb)) = (a.get(cell), b.get(cell)) {
            if !same_val(&va, &vb) {
                eqs.push(val_equal(&va, &vb));
            }
        }
    }
    BoolExpr::and(eqs)
}

fn collect_stmt_types(
    spec: &Spec,
    stmts: &[Stmt],
    types: &mut Vec<usize>,
    call_stack: &mut Vec<usize>,
    visited_actions: &mut [bool],
) {
    let res_idx = |name: &str| spec.resources.iter().position(|r| r.name == name);
    for st in stmts {
        match &st.kind {
            StmtKind::Assume { cond } => collect_read_types(cond, types),
            StmtKind::Assign { value, .. } => collect_read_types(value, types),
            StmtKind::Create { res_name, fields, .. } | StmtKind::Upsert { res_name, fields, .. } => {
                if let Some(t) = res_idx(res_name) {
                    push_unique(types, t);
                }
                for (_, expr) in fields {
                    collect_read_types(expr, types);
                }
            }
            StmtKind::Delete { target_name, by_key } => {
                if let Some(key) = by_key {
                    if let Some(t) = res_idx(target_name) {
                        push_unique(types, t);
                    }
                    collect_read_types(key, types);
                }
            }
            StmtKind::Query { res_name, filter_values, .. } => {
                if let Some(t) = res_idx(res_name) {
                    push_unique(types, t);
                }
                for expr in filter_values.iter().flatten() {
                    collect_read_types(expr, types);
                }
            }
            StmtKind::ForQuery { res_name, filter_values, body, .. } => {
                if let Some(t) = res_idx(res_name) {
                    push_unique(types, t);
                }
                for expr in filter_values.iter().flatten() {
                    collect_read_types(expr, types);
                }
                collect_stmt_types(spec, body, types, call_stack, visited_actions);
            }
            StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                for arg in args {
                    collect_read_types(arg, types);
                }
                if let Some(cidx) = spec.actions.iter().position(|a| a.name == *callee) {
                    if !visited_actions[cidx] {
                        visited_actions[cidx] = true;
                        call_stack.push(cidx);
                    }
                }
            }
            StmtKind::Spawn { args, .. } => {
                for arg in args {
                    collect_read_types(arg, types);
                }
            }
            StmtKind::Return { value } => collect_read_types(value, types),
            StmtKind::If { cond, then_body, else_body } => {
                collect_read_types(cond, types);
                collect_stmt_types(spec, then_body, types, call_stack, visited_actions);
                collect_stmt_types(spec, else_body, types, call_stack, visited_actions);
            }
            StmtKind::Tx { body, .. } => collect_stmt_types(spec, body, types, call_stack, visited_actions),
        }
    }
}

/// JSON snapshot `{"state":..., field: value, ...}` of a row under a model.
pub(super) fn fmt_row_snapshot(m: &Model, res: &ResourceDecl, row: &RowValues) -> String {
    let mut parts = Vec::new();
    if let Some(st) = &row.state {
        parts.push(format!("\"state\":{}", super::json_escape_str(&state_name(m, res, st))));
    }
    for (f, val) in res.fields.iter().zip(&row.fields) {
        parts.push(format!("{}:{}", super::json_escape_str(&f.name), fmt_value(m, val)));
    }
    format!("{{{}}}", parts.join(","))
}

pub(super) fn fmt_value(m: &Model, val: &Val) -> String {
    match val {
        Val::Int(l) => Verifier::eval_model_lin(m, l).to_string(),
        Val::Bool(b) => Verifier::eval_model_bool(m, b).to_string(),
    }
}

pub(super) fn state_name(m: &Model, res: &ResourceDecl, st: &LinExpr) -> String {
    let idx = Verifier::eval_model_lin(m, st);
    usize::try_from(idx)
        .ok()
        .and_then(|i| res.states.get(i))
        .cloned()
        .unwrap_or_else(|| "?".to_string())
}
