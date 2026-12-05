//! Symbolic execution of one flow body (action branch or event handler) for the unbounded
//! per-row checks: invariant preservation, dead branches, idempotency and liveness edges.
//!
//! Submodules:
//! - `rows`: row slots, aliasing handles, query/loop selection, reference copies, cell I/O
//! - `calls`: inductive `for` loops, `call`/`let x = call` summaries, havoc rule preservation
//! - `replay`: duplicate-run execution, spawned event delivery, call/loop replay snapshots
//! - `checks`: pre-state invariant assumptions, deferred/cut confirmation, checkpoint checks
//! - `eval`: expression evaluation, uninterpreted static relations/quantifiers, model snapshots
//! - `write_steps`: fast per-write local invariant proof steps
//! - `effects`: static fixpoint action and loop write-effect summaries
//! - `constraints` & `solving`: formula store, equality links, and fact/offset propagation

mod calls;
mod checks;
mod constraints;
mod effects;
mod eval;
mod replay;
mod rows;
mod solving;
mod write_steps;

use std::collections::HashMap;
use std::rc::Rc;

use super::{push_unique, Val, Verifier};
use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, SatResult};
use constraints::{same_val, ConstraintStore, StoreMark};
pub(super) use effects::{BodyEffects, Cell};
use effects::{field_cell_of, resource_type};
pub(super) use eval::{fmt_row_snapshot, fmt_value, state_name, val_equal};
pub(super) use replay::collect_read_types;
use replay::{CallReplay, EnvKey, LoopReplay};
use write_steps::WriteStep;

/// Rules that read other rows are assumed on rows reached while assuming the rules of other
/// rows (each assumption may reach further rows) up to this many references deep, and beyond it
/// as long as the chain of references has not come back to a type.
const MAX_ASSUMPTION_DEPTH: usize = 2;

/// How many rows one run assumes reference-following rules on beyond `MAX_ASSUMPTION_DEPTH`.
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
        replay::collect_read_cells(body, &mut read_cells);
        let mut read_types = vec![ridx];
        for &(t, _) in &read_cells {
            push_unique(&mut read_types, t);
        }
        for &t in &read_types {
            push_unique(&mut read_cells, (t, Cell::Alive));
        }
        let mut foreign_types = Vec::new();
        replay::collect_reference_read_types(body, var, &mut foreign_types);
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
    name: String,
    id: LinExpr,
    pre: RowValues,
    cur: RowValues,
    stamp: u64,
    created: bool,
    by_reference: bool,
    pre_fully_assumed: bool,
    skipped_rules: Option<SkippedRules>,
    bound_by_rules: bool,
    initial: (RowValues, u64),
    last_writes: Vec<(Cell, SrcLoc)>,
    handle_written: Vec<Cell>,
    flow_written: Vec<Cell>,
    may_break_rules: bool,
    facts: Vec<(BoolExpr, BoolExpr)>,
    known_constants: Vec<(BoolExpr, LinExpr, i64)>,
    took_over: Option<(RowValues, Vec<(usize, RowValues)>)>,
    introduced_by: Option<BoolExpr>,
}

impl RowSlot {
    fn note_write(&mut self, cell: Cell, loc: SrcLoc) {
        self.last_writes.retain(|(c, _)| *c != cell);
        self.last_writes.push((cell, loc));
    }

    fn note_handle_write(&mut self, cell: Cell) {
        push_unique(&mut self.handle_written, cell);
    }
}

/// A name for "one of these rows": `(slot, chosen)` pairs, exactly one of which is chosen.
struct Handle {
    ridx: usize,
    options: Vec<(usize, BoolExpr)>,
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
    Commit,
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
    pub rules_cut: bool,
    pub before: RowValues,
    pub after: RowValues,
}

#[derive(Clone)]
enum Binding {
    Row(usize),
    Scalar(Val),
}

/// What changed since the last commit point and must be checked at the next one.
#[derive(Clone, Default)]
struct PendingChecks {
    dirty_cells: Vec<(usize, Cell)>,
    changed_cells: Vec<(usize, Cell)>,
    last_write: Option<SrcLoc>,
    steps: Vec<Rc<WriteStep>>,
    changed_without_step: Vec<(usize, bool)>,
    type_havocs: Vec<usize>,
}

impl PendingChecks {
    fn mark(&mut self, slot: Option<usize>, ridx: usize, cell: Cell) {
        if let Some(s) = slot {
            push_unique(&mut self.dirty_cells, (s, cell));
        }
        push_unique(&mut self.changed_cells, (ridx, cell));
    }

    fn union(&mut self, other: &PendingChecks) {
        for &entry in &other.dirty_cells {
            push_unique(&mut self.dirty_cells, entry);
        }
        for &entry in &other.changed_cells {
            push_unique(&mut self.changed_cells, entry);
        }
        self.last_write = self.last_write.or(other.last_write);
        self.union_steps(other);
    }
}

/// The part of the execution state an `if` arm changes (restored for the next arm, merged after).
#[derive(Clone)]
struct BranchState {
    cells: Vec<(RowValues, u64)>,
    live: BoolExpr,
    pending: PendingChecks,
    observed: bool,
}

/// A change to every row of a type, also applied to slots allocated afterwards.
enum TypeWideChange {
    Havoc { ridx: usize, cells: Vec<Cell>, guard: BoolExpr },
    Kill { ridx: usize, key: LinExpr, guard: BoolExpr },
    Drain { ridx: usize, filters: Vec<QueryFilter>, guard: BoolExpr },
}

/// An event a run spawned: its arguments as bound when spawned (`None` when unbound), and guard.
pub(super) struct SpawnedEvent {
    pub event: String,
    args: Vec<Option<Binding>>,
    guard: BoolExpr,
}

/// The state of a duplicate run (idempotency check).
struct DuplicateRun {
    stopped: BoolExpr,
    committed: Vec<RowValues>,
}

/// `col == value` in a query's `by(...)`.
#[derive(Clone)]
struct QueryFilter {
    ridx: usize,
    cell: Cell,
    value: Val,
    expr: Expr,
}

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

/// One row a write through a handle may change.
#[derive(Clone)]
pub(super) struct WriteTarget {
    pub slot: usize,
    pub chosen: BoolExpr,
    pub option: usize,
}

/// Static predicates over integer/id arguments whose truth value never changes during a flow.
#[derive(Clone, Copy, PartialEq, Eq)]
enum StaticFn {
    Relation(usize),
    Group(usize),
    KeyDelete(usize),
}

struct StaticApplication {
    function: StaticFn,
    args: Vec<LinExpr>,
    holds: BoolExpr,
}

/// Why a row's reference-following rules were not assumed (see `RowSlot::skipped_rules`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SkippedRules {
    Cut,
    Deferred,
}

/// How `check_rule_on` asks its question.
#[derive(Clone, Copy)]
enum CheckMode {
    DistinctRowsFirst,
    Exact,
}

enum SlotKind {
    Existing,
    Created,
    CreatedByCall,
    Reference(LinExpr),
}

pub(super) struct SymExec<'v, 'a> {
    verifier: &'v Verifier<'a>,
    rules: &'v [InvariantRule],
    store: ConstraintStore,
    slots: Vec<RowSlot>,
    handles: Vec<Handle>,
    slot_views: HashMap<usize, usize>,
    bindings: Vec<(String, Binding)>,
    pub assumptions: Vec<BoolExpr>,
    focused_assumptions: Vec<(usize, BoolExpr)>,
    handles_read: Option<Vec<usize>>,
    pub cell_writes: Vec<CellWrite>,
    pub state_writes: Vec<StateWrite>,
    pub if_points: Vec<IfPoint>,
    pub rule_checks: Vec<RuleCheck>,
    pub check_rules: bool,
    pub model_concurrency: bool,
    pub mutated_types: Vec<usize>,
    pub saw_nonlinear: bool,
    pub assumptions_cut: bool,
    deep_assumed_rows: usize,
    confirmation_rows_left: usize,
    confirmed_rows: Vec<(usize, SkippedRules)>,
    slots_before_check: Option<usize>,
    deferred_rows_needed: Vec<usize>,
    type_wide_changes: Vec<TypeWideChange>,
    window_writes: Vec<(usize, Cell)>,
    window_havocs: Vec<(usize, Cell)>,
    havocking: bool,
    window_distrusted: Vec<usize>,
    pub hypotheses: Option<Rc<Hypotheses>>,
    pub loop_breaks_found: Vec<(SrcLoc, usize)>,
    live: BoolExpr,
    pending: PendingChecks,
    observed_since_rebase: bool,
    tx_depth: usize,
    environment: HashMap<EnvKey, Binding>,
    environment_occurrences: HashMap<(usize, usize, usize, &'static str), usize>,
    call_replays: HashMap<EnvKey, CallReplay>,
    loop_replays: HashMap<EnvKey, LoopReplay>,
    replaying: bool,
    tracking_reads: bool,
    reading_pre_state: bool,
    focus: Option<(usize, usize)>,
    assumption_chain: Vec<usize>,
    static_applications: Vec<StaticApplication>,
    quantifier_values: Vec<(String, BoolExpr)>,
    cell_epochs: HashMap<(usize, Cell), u64>,
    change_counter: u64,
    generation: u64,
    read_cache: HashMap<(usize, Cell), (Vec<Val>, Val)>,
    same_reference_ids: HashMap<(usize, usize), BoolExpr>,
    cache_log: Vec<CachedDefinition>,
    reference_handles: Vec<(usize, LinExpr, usize)>,
    next_label: Vec<i64>,
    next_stamp: u64,
    may_change_type: Option<Vec<bool>>,
    next_step_id: u64,
    distinct_rows: Vec<BoolExpr>,
    duplicate_run: Option<DuplicateRun>,
    query_stmt_loc: Option<SrcLoc>,
    enclosing_guards: Vec<BoolExpr>,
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
            params.iter().filter_map(|p| Some((p.name.clone(), resource_type(&p.ty)?))).collect();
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
    pub fn run(&mut self, flow: &Flow) {
        if self.may_change_type.is_none() {
            self.analyse_changed_types(&flow.params, &[&flow.body]);
        }
        if flow.entry_state.is_none() {
            let actor_val = self.fresh_value(&ValueType::Actor);
            self.bindings.push(("actor".to_string(), Binding::Scalar(actor_val)));
        }
        for p in &flow.params {
            let binding = match resource_type(&p.ty) {
                Some(ridx) => Binding::Row(self.bind_existing_row(ridx, &p.name, true, &BoolExpr::True)),
                None => Binding::Scalar(self.fresh_value(&p.ty)),
            };
            self.bindings.push((p.name.clone(), binding));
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

    pub(self) fn start_run(&mut self, replaying: bool) {
        self.replaying = replaying;
        self.environment_occurrences.clear();
        self.live = BoolExpr::True;
        self.tx_depth = 0;
    }

    pub(self) fn exec_flow_body(&mut self, exec: impl FnOnce(&mut Self)) {
        let params_len = self.bindings.len();
        self.tracking_reads = true;
        exec(self);
        self.tracking_reads = false;
        self.bindings.truncate(params_len);
    }

    /// Is `assume`s `[..assumptions_len]` and `goals` satisfiable? Confirmed under non-cut
    /// skipped rules (`confirm_answer`).
    pub fn query(&mut self, assumptions_len: usize, goals: &[BoolExpr]) -> SatResult {
        let answer = self.store.query(&self.assumptions[..assumptions_len], goals);
        match self.confirm_answer(assumptions_len, goals, &[], answer.clone(), false) {
            (SatResult::Unknown, true) => answer,
            (confirmed, _) => confirmed,
        }
    }

    pub fn query_mentioning(&self, assumptions_len: usize, goals: &[BoolExpr], shown: &[&Val]) -> SatResult {
        self.store.query_mentioning(&self.assumptions[..assumptions_len], goals, shown)
    }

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

    pub(self) fn exec_block(&mut self, stmts: &[Stmt], guard: &BoolExpr) {
        for st in stmts {
            if matches!(self.live, BoolExpr::False) {
                break;
            }
            self.exec_stmt(st, guard);
        }
    }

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
                let handle = self.exec_create(ridx, &name, fields, guard, st.loc);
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
                    Binding::Row(self.select_row(ridx, v, true, &filters, guard))
                } else {
                    self.environment(st.loc, "query", |ex| Binding::Row(ex.select_row(ridx, v, true, &filters, guard)))
                };
                self.query_stmt_loc = None;
                self.bindings.push((v.clone(), binding));
            }
            StmtKind::Call { callee, args, .. } => self.exec_call(callee, args, None, guard, st.loc),
            StmtKind::LetCall { var_name, callee, args, .. } => {
                self.exec_call(callee, args, Some(var_name), guard, st.loc);
            }
            StmtKind::Spawn { event_name, args, .. } => {
                if self.record_spawns {
                    let mapped_args = args
                        .iter()
                        .map(|arg| match &arg.kind {
                            ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. }
                                if self.lookup_row(name).is_some() =>
                            {
                                self.lookup(name).cloned()
                            }
                            _ => Some(Binding::Scalar(self.eval(arg))),
                        })
                        .collect();
                    self.spawned.push(SpawnedEvent {
                        event: event_name.clone(),
                        args: mapped_args,
                        guard: guard.clone(),
                    });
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
            StmtKind::FnCall { .. } | StmtKind::ReturnQuery { .. } => {}
        }
    }

    pub(self) fn continue_only_where(&mut self, guard: &BoolExpr, holds: BoolExpr) {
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

    pub(super) fn record_state_write(&mut self, handle: usize, value: &Expr, guard: &BoolExpr) {
        let Some(Val::Int(before)) = self.read_cell(handle, Cell::State) else { return };
        let after = self.eval(value).into_int();
        let ridx = self.handles[handle].ridx;
        self.state_writes.push(StateWrite { ridx, guard: guard.clone(), before, after, assumptions_len: None });
    }

    pub(self) fn exec_arms(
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

    fn begin_transaction(&mut self, guard: &BoolExpr, loc: SrcLoc) {
        if self.model_concurrency && self.observed_since_rebase {
            self.commit(guard, loc);
            self.rebase();
        } else if self.duplicate_run.is_some() {
            self.record_duplicate_commit(guard);
        }
    }

    pub(self) fn commit(&mut self, guard: &BoolExpr, loc: SrcLoc) {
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

    fn commit_returned_path(&mut self, guard: &BoolExpr, loc: SrcLoc) {
        if self.check_rules {
            self.check_pending_rules(Checkpoint::Commit, guard, loc);
        }
        self.record_duplicate_commit(guard);
        self.pending = PendingChecks::default();
    }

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
        for idx in 0..self.slots.len() {
            let cells = self.slots[idx].pre.cells();
            self.link_to_earlier_copies(idx, &cells, true);
        }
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
        self.type_wide_changes.clear();
        self.window_writes.clear();
        self.window_havocs.clear();
        self.window_distrusted.clear();
        self.generation += 1;
        self.observed_since_rebase = false;
    }
}

/// Where the flow ends (for findings at the final commit point).
pub(self) fn end_loc(body: &[Stmt]) -> SrcLoc {
    body.last().map_or(SrcLoc { line: 0, col: 0, file: 0 }, |st| st.loc)
}
