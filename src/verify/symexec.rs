//! Symbolic execution of one flow body (action branch or event handler) for the unbounded
//! per-row checks: invariant preservation, dead branches, idempotency and liveness edges.
//!
//! Memory model. Every row the flow touches (parameters, queried/looped/created/upserted rows,
//! rows returned by calls, rows reached through `ref` fields) is a *handle*: a Skolem constant
//! "some row of R" with a symbolic id, its pre-state values and its current values. Handles of
//! one type may denote the same row: rows with equal ids share their pre-state, a write through
//! one handle updates every handle whose id is equal (`id_k == id_h ? new : old`), and a handle
//! bound mid-flow starts from the current values of any earlier handle with the same id. So
//! aliasing is modelled exactly without enumerating partitions, and the encoding stays
//! quadratic in the (small) number of handles per type.
//!
//! `if`/`else` is encoded with path guards (`guard -> new value`, `!guard -> old value`)
//! instead of enumerating paths, so no path is ever dropped.
//!
//! Invariant rules are checked on every handle written through, and, for rules that read other
//! rows through references, on one more row that no handle denotes (rows the flow never bound
//! keep their valid pre-state, but what their references point to may have changed).
//!
//! Further effects modelled here: `for` loops (inductively, see `exec_loop`), values read
//! before a row is locked going stale (`refresh_stale_row`), and relations, group membership
//! and quantifiers in conditions as unknown but deterministic values.

use super::{Val, Verifier};
use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, Model, SatResult, Solver};

/// Rule assumptions on rows reached through references are only made this many references
/// deep (dropping an assumption is sound; it only weakens the pre-state).
const MAX_ASSUMPTION_DEPTH: usize = 2;

/// A `forall v: R => body(v)` conjunct of a rule. The body may read other rows through `ref`
/// fields, relations and groups, but contains no nested quantifier.
pub(super) struct InvariantRule {
    pub name: String,
    pub var: String,
    pub ridx: usize,
    pub body: Expr,
    /// The body only reads `var`'s own fields, so it can be assumed on any single row's values.
    pub row_local: bool,
    /// `ridx` plus every type the body reaches through references.
    pub read_types: Vec<usize>,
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

#[derive(Clone)]
pub(super) struct SymRow {
    pub ridx: usize,
    pub name: String,
    pub id: LinExpr,
    /// False once the row is deleted on the current path (or before it is created).
    pub alive: BoolExpr,
    pub state: Option<LinExpr>,
    pub fields: Vec<Val>,
    pub created: bool,
    /// Some cell was written through this handle (or havocked by a loop or a concurrent flow).
    /// Handles only updated as possible aliases of a written row need no rule check of their
    /// own: when they are that row, they hold the same values as the touched handle.
    pub touched: bool,
    /// Reached through a `ref` field: its id is a field value, not a label (`fresh_row_label`).
    pub by_reference: bool,
    /// Witnesses and scratch value sets: later writes do not update them and later handles are
    /// not related to them, so they describe the state at the moment they were made.
    pub detached: bool,
}

/// An assignment (or create/upsert initializer) of `row.field` (`None` = `.state`).
pub(super) struct FieldWrite {
    pub row: usize,
    pub field: Option<usize>,
    pub loc: SrcLoc,
}

/// A `.state` assignment, for building the liveness transition graph.
pub(super) struct StateWrite {
    pub row: usize,
    pub guard: BoolExpr,
    pub before: LinExpr,
    pub after: LinExpr,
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
    /// After the whole body (the committed result).
    FlowEnd,
    /// After one loop iteration from any valid state (the inductive step, see `exec_loop`).
    LoopIteration,
}

/// The outcome of "can rule `rule` fail on some row at this checkpoint?".
pub(super) struct RuleCheck {
    pub rule: usize,
    pub checkpoint: Checkpoint,
    pub loc: SrcLoc,
    pub result: SatResult,
    /// The checked row before the flow and at the checkpoint.
    pub row_before: SymRow,
    pub row_at_check: SymRow,
    /// The flow's handle that was checked; `None` for a row the flow never bound.
    pub hit: Option<usize>,
}

#[derive(Clone)]
enum Binding {
    Row(usize),
    Scalar(Val),
}

/// One cell of a row.
#[derive(Clone, Copy, PartialEq)]
enum Slot {
    State,
    Field(usize),
    Alive,
}

impl Slot {
    fn of_field(field: Option<usize>) -> Self {
        field.map_or(Slot::State, Slot::Field)
    }
}

/// Relations and group membership never change during a flow: they are functions of their
/// arguments, so equal arguments must give equal results (Ackermann encoding).
struct StaticApplication {
    /// `(is_group, relation or group index)`.
    function: (bool, usize),
    args: Vec<LinExpr>,
    holds: BoolExpr,
}

/// Cells a loop body may write, for havocking the state "after some earlier iterations".
#[derive(Default)]
struct LoopEffects {
    slots: Vec<(usize, Slot)>,
    /// Types the body writes, creates or upserts (whose rules an iteration can break).
    touched_types: Vec<usize>,
}

pub(super) struct SymExec<'v, 'a> {
    verifier: &'v Verifier<'a>,
    rules: &'v [InvariantRule],
    pub solver: Solver,
    /// Row values before the flow ran, parallel to `rows`.
    pub pre_rows: Vec<SymRow>,
    pub rows: Vec<SymRow>,
    /// `guard -> cond` for every `assume` (kept apart so checks can use a prefix of them).
    pub assumptions: Vec<BoolExpr>,
    pub writes: Vec<FieldWrite>,
    pub state_writes: Vec<StateWrite>,
    pub if_points: Vec<IfPoint>,
    /// Only filled when `check_rules` is set (the invariant check).
    pub rule_checks: Vec<RuleCheck>,
    pub check_rules: bool,
    /// Resource types the flow writes, creates, upserts or deletes rows of.
    pub mutated_types: Vec<usize>,
    bindings: Vec<(String, Binding)>,
    /// Values read from the environment (queries, call results, loop rows) in run order,
    /// so a second run of the same body (idempotency) sees the same rows and results.
    environment_reads: Vec<Binding>,
    replay_cursor: Option<usize>,
    /// A non-linear product was replaced by an unknown value: models may be spurious.
    pub saw_nonlinear: bool,
    /// Per type, bumped on every change to its rows; while 0, every handle equals its pre-state.
    type_epoch: Vec<u32>,
    /// `(type, cells, guard)` havocked by loops: rows bound later that are not an earlier handle
    /// may have any valid values in those cells.
    loop_havocs: Vec<(usize, Vec<Slot>, BoolExpr)>,
    /// Handles whose fields the body read; such values are stale once the row is (re-)locked.
    read_rows: Vec<usize>,
    held_locks: Vec<usize>,
    /// Set while evaluating flow statements (not rule assumptions or checks).
    tracking_reads: bool,
    /// Rule assumptions are evaluated on pre-state values rather than current ones.
    reading_pre_state: bool,
    assumption_depth: usize,
    static_applications: Vec<StaticApplication>,
    /// `((a, b), same)` with `a < b`: the alias literal of two handles (see `ids_equal`).
    same_row_vars: Vec<((usize, usize), BoolExpr)>,
    /// Quantifiers in flow conditions are unknown but fixed per state: `(key, value)`.
    quantifier_values: Vec<(String, BoolExpr)>,
}

impl<'v, 'a> SymExec<'v, 'a> {
    pub fn new(verifier: &'v Verifier<'a>, rules: &'v [InvariantRule]) -> Self {
        Self {
            verifier,
            rules,
            solver: Solver::new(),
            pre_rows: Vec::new(),
            rows: Vec::new(),
            assumptions: Vec::new(),
            writes: Vec::new(),
            state_writes: Vec::new(),
            if_points: Vec::new(),
            rule_checks: Vec::new(),
            check_rules: false,
            mutated_types: Vec::new(),
            bindings: Vec::new(),
            environment_reads: Vec::new(),
            replay_cursor: None,
            saw_nonlinear: false,
            type_epoch: vec![0; verifier.spec.resources.len()],
            loop_havocs: Vec::new(),
            read_rows: Vec::new(),
            held_locks: Vec::new(),
            tracking_reads: false,
            reading_pre_state: false,
            assumption_depth: 0,
            static_applications: Vec::new(),
            same_row_vars: Vec::new(),
            quantifier_values: Vec::new(),
        }
    }

    /// Binds the flow parameters and executes its body once.
    pub fn run(&mut self, flow: &Flow) {
        for p in &flow.params {
            let binding = match p.ty {
                ValueType::Resource { res_idx: Some(ridx), .. } => Binding::Row(self.alloc_existing_row(ridx, &p._name)),
                _ => Binding::Scalar(self.fresh_value(&p.ty)),
            };
            self.bindings.push((p._name.clone(), binding));
        }
        if let Some((pname, sidx)) = &flow.entry_state {
            if let Some(st) = self.lookup_row(pname).and_then(|row| self.rows[row].state.clone()) {
                self.assumptions.push(BoolExpr::eq_lin(&st, &LinExpr::constant(*sidx as i64)));
            }
        }
        self.exec_body(flow);
    }

    /// Executes the body a second time on the resulting state (a duplicate delivery),
    /// re-reading the same rows and call results as the first run. The entry state is not
    /// re-checked: a duplicate is treated as re-running the same handler.
    pub fn run_again(&mut self, flow: &Flow) {
        self.replay_cursor = Some(0);
        self.exec_body(flow);
    }

    fn exec_body(&mut self, flow: &Flow) {
        let params_len = self.bindings.len();
        self.tracking_reads = true;
        self.exec_block(&flow.body, &BoolExpr::True);
        self.tracking_reads = false;
        self.bindings.truncate(params_len);
    }

    pub fn assert_all_assumptions(&mut self) {
        for a in self.assumptions.clone() {
            self.solver.assert(a);
        }
    }

    /// Checks the committed result: every rule reading a type the flow changed.
    pub fn check_rules_at_flow_end(&mut self) {
        let Some(loc) = self.writes.last().map(|w| w.loc) else { return };
        let mutated = self.mutated_types.clone();
        self.check_rules_now(Checkpoint::FlowEnd, &BoolExpr::True, loc, |rule| {
            rule.read_types.iter().any(|t| mutated.contains(t))
        });
    }

    /* ---- Statements ---- */

    fn exec_block(&mut self, stmts: &[Stmt], guard: &BoolExpr) {
        for st in stmts {
            self.exec_stmt(st, guard);
        }
    }

    fn exec_stmt(&mut self, st: &Stmt, guard: &BoolExpr) {
        match &st.kind {
            StmtKind::Assume { cond } => {
                let holds = self.eval(cond).into_bool();
                self.assumptions.push(BoolExpr::implies(guard.clone(), holds));
            }
            StmtKind::Assign { target_name, field_name, value } => {
                // Sema guarantees assignment targets are resource variables, which are always bound.
                let Some(row) = self.lookup_row(target_name) else { return };
                let new_value = self.eval(value);
                let field = self.field_slot(self.rows[row].ridx, field_name);
                if field.is_none() {
                    let before = self.rows[row].state.clone().unwrap_or(LinExpr::constant(0));
                    self.state_writes.push(StateWrite {
                        row,
                        guard: guard.clone(),
                        before,
                        after: new_value.clone().into_int(),
                    });
                }
                self.write(row, Slot::of_field(field), new_value, guard);
                self.writes.push(FieldWrite { row, field, loc: st.loc });
            }
            StmtKind::Create { var_name, res_name, fields } => {
                let Some(ridx) = self.resource_idx(res_name) else { return };
                let name = var_name.clone().unwrap_or_else(|| format!("new {}", res_name));
                let row = self.alloc_created_row(ridx, &name, guard);
                if self.verifier.spec.resources[ridx].initial_state_idx.is_some() {
                    self.writes.push(FieldWrite { row, field: None, loc: st.loc });
                }
                self.apply_initializers(row, fields, &BoolExpr::True, st.loc);
                self.bind_optional(var_name, Binding::Row(row));
            }
            StmtKind::Upsert { var_name, res_name, fields } => {
                let Some(ridx) = self.resource_idx(res_name) else { return };
                let name = var_name.clone().unwrap_or_else(|| format!("upserted {}", res_name));
                let first_run = self.replay_cursor.is_none();
                let Binding::Row(row) = self.read_environment(|ex| Binding::Row(ex.alloc_existing_row(ridx, &name)))
                else {
                    return;
                };
                self.note_mutated(ridx);
                // Either an existing row is updated or a new one starts in the initial state
                // (on a repeated run the row certainly exists already).
                if first_run {
                    if let Some(initial) = self.verifier.spec.resources[ridx].initial_state_idx {
                        let is_new = BoolExpr::and(vec![guard.clone(), BoolExpr::Var(self.solver.fresh_bool())]);
                        self.write(row, Slot::State, Val::Int(LinExpr::constant(initial as i64)), &is_new);
                    }
                }
                self.apply_initializers(row, fields, guard, st.loc);
                self.bind_optional(var_name, Binding::Row(row));
            }
            StmtKind::Delete { target_name, by_key: None } => {
                if let Some(row) = self.lookup_row(target_name) {
                    self.write(row, Slot::Alive, Val::Bool(BoolExpr::False), guard);
                }
            }
            StmtKind::Delete { by_key: Some(_), .. } => {}
            StmtKind::Query { var_name, res_name, .. } => {
                let (Some(v), Some(ridx)) = (var_name, self.resource_idx(res_name)) else { return };
                let binding = self.read_environment(|ex| Binding::Row(ex.alloc_existing_row(ridx, v)));
                self.bindings.push((v.clone(), binding));
            }
            StmtKind::LetCall { var_name, callee, .. } => {
                let return_type = self.call_return_type(callee);
                let binding = self.read_environment(|ex| match return_type {
                    ValueType::Resource { res_idx: Some(ridx), .. } => Binding::Row(ex.alloc_existing_row(ridx, var_name)),
                    ref ty => Binding::Scalar(ex.fresh_value(ty)),
                });
                self.bindings.push((var_name.clone(), binding));
            }
            StmtKind::Call { .. } | StmtKind::Spawn { .. } | StmtKind::Return { .. } => {}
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
                let then_guard = self.name_guard(BoolExpr::and(vec![guard.clone(), holds.clone()]));
                let else_guard = self.name_guard(BoolExpr::and(vec![guard.clone(), BoolExpr::not(holds)]));
                self.exec_scoped(then_body, &then_guard);
                self.exec_scoped(else_body, &else_guard);
            }
            StmtKind::Tx { locks, body, .. } => {
                let held_before = self.held_locks.len();
                for lock in locks {
                    let Some(row) = self.lookup_row(lock) else { continue };
                    if self.held_locks.contains(&row) {
                        continue;
                    }
                    // A duplicate run re-reads the state the first run left, not a newer one.
                    if self.replay_cursor.is_none() {
                        self.refresh_stale_row(row, guard);
                    }
                    self.held_locks.push(row);
                }
                self.exec_block(body, guard);
                self.held_locks.truncate(held_before);
            }
            StmtKind::ForQuery { var_name, res_name, body, .. } => {
                let Some(ridx) = self.resource_idx(res_name) else { return };
                self.exec_loop(st.loc, var_name, ridx, body, guard);
            }
        }
    }

    fn exec_scoped(&mut self, stmts: &[Stmt], guard: &BoolExpr) {
        let saved = self.bindings.len();
        self.exec_block(stmts, guard);
        self.bindings.truncate(saved);
    }

    /// `for v in query R { body }` runs the body once per matching row, any number of times.
    /// Encoded inductively: the cells the body writes are havocked to "the values after some
    /// earlier iterations", then one iteration runs on a fresh row. A havocked row is assumed
    /// to satisfy the row-local rules only if it did at loop entry, and the invariant check
    /// proves that one iteration from such a state preserves every rule (the inductive step),
    /// so the post-loop state over-approximates every iteration count.
    fn exec_loop(&mut self, loc: SrcLoc, var_name: &str, ridx: usize, body: &[Stmt], guard: &BoolExpr) {
        let Binding::Scalar(Val::Bool(loop_runs)) =
            self.read_environment(|ex| Binding::Scalar(Val::Bool(BoolExpr::Var(ex.solver.fresh_bool()))))
        else {
            return;
        };
        let body_guard = self.name_guard(BoolExpr::and(vec![guard.clone(), loop_runs]));
        let effects = self.loop_effects(var_name, ridx, body);
        self.havoc_loop_cells(&effects.slots, &body_guard);

        let row = self.read_environment(|ex| Binding::Row(ex.alloc_existing_row(ridx, var_name)));
        let saved = self.bindings.len();
        self.bindings.push((var_name.to_string(), row));
        self.exec_block(body, &body_guard);
        self.bindings.truncate(saved);

        if self.check_rules && !effects.touched_types.is_empty() {
            // Checked now, with the assumptions so far: a later `assume` cannot undo an
            // iteration that already left a row invalid for the next one.
            let touched = effects.touched_types;
            self.check_rules_now(Checkpoint::LoopIteration, &body_guard, loc, |rule| {
                rule.read_types.iter().any(|t| touched.contains(t))
            });
        }
    }

    /// The cells a loop body can write (resolving names bound inside the body by their type).
    fn loop_effects(&self, var_name: &str, ridx: usize, body: &[Stmt]) -> LoopEffects {
        let mut effects = LoopEffects::default();
        let mut inner_rows = vec![(var_name.to_string(), ridx)];
        self.collect_loop_effects(body, &mut inner_rows, &mut effects);
        effects
    }

    fn collect_loop_effects(&self, stmts: &[Stmt], inner_rows: &mut Vec<(String, usize)>, out: &mut LoopEffects) {
        let row_type = |inner: &[(String, usize)], name: &str| {
            inner
                .iter()
                .rev()
                .find(|(n, _)| n == name)
                .map(|(_, t)| *t)
                .or_else(|| self.lookup_row(name).map(|r| self.rows[r].ridx))
        };
        let add = |out: &mut LoopEffects, t: usize, slot: Option<Slot>| {
            if let Some(slot) = slot {
                if !out.slots.contains(&(t, slot)) {
                    out.slots.push((t, slot));
                }
            }
            if !out.touched_types.contains(&t) {
                out.touched_types.push(t);
            }
        };
        for st in stmts {
            match &st.kind {
                StmtKind::Assign { target_name, field_name, .. } => {
                    if let Some(t) = row_type(inner_rows, target_name) {
                        add(out, t, Some(Slot::of_field(self.field_slot(t, field_name))));
                    }
                }
                StmtKind::Delete { target_name, by_key: None } => {
                    if let Some(t) = row_type(inner_rows, target_name) {
                        add(out, t, Some(Slot::Alive));
                    }
                }
                StmtKind::Create { var_name, res_name, .. } => {
                    // New rows: nothing existing changes, but the rules on them must hold.
                    if let Some(t) = self.resource_idx(res_name) {
                        add(out, t, None);
                        if let Some(v) = var_name {
                            inner_rows.push((v.clone(), t));
                        }
                    }
                }
                StmtKind::Upsert { var_name, res_name, fields } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        add(out, t, Some(Slot::State));
                        for (fname, _) in fields {
                            add(out, t, Some(Slot::of_field(self.field_slot(t, fname))));
                        }
                        if let Some(v) = var_name {
                            inner_rows.push((v.clone(), t));
                        }
                    }
                }
                StmtKind::Query { var_name: Some(v), res_name, .. } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        inner_rows.push((v.clone(), t));
                    }
                }
                StmtKind::LetCall { var_name, callee, .. } => {
                    if let ValueType::Resource { res_idx: Some(t), .. } = self.call_return_type(callee) {
                        inner_rows.push((var_name.clone(), t));
                    }
                }
                StmtKind::ForQuery { var_name, res_name, body, .. } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        inner_rows.push((var_name.clone(), t));
                    }
                    self.collect_loop_effects(body, inner_rows, out);
                }
                StmtKind::If { then_body, else_body, .. } => {
                    self.collect_loop_effects(then_body, inner_rows, out);
                    self.collect_loop_effects(else_body, inner_rows, out);
                }
                StmtKind::Tx { body, .. } => self.collect_loop_effects(body, inner_rows, out),
                _ => {}
            }
        }
    }

    /// Gives every handle of a written type unknown values (shared by aliases) in the written
    /// cells when the loop runs; a row valid at loop entry stays valid (row-local rules).
    fn havoc_loop_cells(&mut self, slots: &[(usize, Slot)], loop_guard: &BoolExpr) {
        for ridx in dedup(slots.iter().map(|(t, _)| *t)) {
            let cells: Vec<Slot> = slots.iter().filter(|(t, _)| *t == ridx).map(|(_, s)| *s).collect();
            self.note_changed(ridx);
            let handles = self.tracked_handles(ridx, self.rows.len());
            for (i, &k) in handles.iter().enumerate() {
                let valid_at_entry = self.row_local_rules_hold(k);
                for &slot in &cells {
                    let Some(old) = self.cell(k, slot) else { continue };
                    let unknown = self.fresh_like(&old);
                    for &h in &handles[..i] {
                        let same_row = self.ids_equal(h, k);
                        let earlier = self.cell(h, slot).expect("same type, same cells");
                        let agree = val_equal(&unknown, &earlier);
                        self.solver.assert(BoolExpr::implies(BoolExpr::and(vec![loop_guard.clone(), same_row]), agree));
                    }
                    let merged = self.ite(loop_guard, unknown, old);
                    self.set_cell(k, slot, merged);
                }
                self.rows[k].touched = true;
                let when = BoolExpr::and(vec![loop_guard.clone(), valid_at_entry]);
                self.assume_row_local_rules(k, &when);
            }
            self.loop_havocs.push((ridx, cells, loop_guard.clone()));
        }
    }

    /// A row locked by this `tx` whose values the flow read earlier (outside this lock): another
    /// flow may have changed it in between, so its cells become some other valid row values.
    /// Rows the flow itself already wrote keep their values (so its own writes are still checked).
    fn refresh_stale_row(&mut self, row: usize, guard: &BoolExpr) {
        let ridx = self.rows[row].ridx;
        let read_rows: Vec<usize> = self.read_rows.iter().copied().filter(|&h| self.rows[h].ridx == ridx).collect();
        let read_same_row: Vec<BoolExpr> = read_rows.into_iter().map(|h| self.ids_equal(h, row)).collect();
        if read_same_row.is_empty() {
            return;
        }
        let written_rows = dedup(self.writes.iter().map(|w| w.row).filter(|&w| self.rows[w].ridx == ridx));
        let written_same_row: Vec<BoolExpr> = written_rows.into_iter().map(|w| self.ids_equal(w, row)).collect();
        let refresh = self.name_guard(BoolExpr::and(vec![
            guard.clone(),
            BoolExpr::or(read_same_row),
            BoolExpr::not(BoolExpr::or(written_same_row)),
        ]));
        let name = self.rows[row].name.clone();
        let concurrent = self.alloc_scratch_values(ridx, &name, self.rows[row].id.clone());
        self.assume_row_local_rules(concurrent, &BoolExpr::True);
        self.note_changed(ridx);
        for k in self.tracked_handles(ridx, self.rows.len()) {
            let hit = BoolExpr::and(vec![refresh.clone(), self.ids_equal(k, row)]);
            for slot in self.value_slots(ridx) {
                let (Some(new), Some(old)) = (self.cell(concurrent, slot), self.cell(k, slot)) else { continue };
                let merged = self.ite(&hit, new, old);
                self.set_cell(k, slot, merged);
            }
        }
        self.rows[row].touched = true;
    }

    fn apply_initializers(&mut self, row: usize, fields: &[(String, Expr)], guard: &BoolExpr, loc: SrcLoc) {
        for (fname, value) in fields {
            let new_value = self.eval(value);
            let field = self.field_slot(self.rows[row].ridx, fname);
            self.write(row, Slot::of_field(field), new_value, guard);
            self.writes.push(FieldWrite { row, field, loc });
        }
    }

    fn bind_optional(&mut self, var_name: &Option<String>, binding: Binding) {
        if let Some(v) = var_name {
            self.bindings.push((v.clone(), binding));
        }
    }

    /// `slot = guard ? new_value : old value` on `row` and on every handle that may be the same row.
    fn write(&mut self, row: usize, slot: Slot, new_value: Val, guard: &BoolExpr) {
        let ridx = self.rows[row].ridx;
        self.note_mutated(ridx);
        for k in self.tracked_handles(ridx, self.rows.len()) {
            if self.known_distinct(k, row) {
                continue;
            }
            let Some(old) = self.cell(k, slot) else { continue };
            let hit = if k == row {
                guard.clone()
            } else {
                BoolExpr::and(vec![guard.clone(), self.ids_equal(k, row)])
            };
            let merged = self.ite(&hit, new_value.clone(), old);
            self.set_cell(k, slot, merged);
        }
        self.rows[row].touched = true;
    }

    fn ite(&mut self, guard: &BoolExpr, then_val: Val, else_val: Val) -> Val {
        if matches!(guard, BoolExpr::True) {
            return then_val;
        }
        match (then_val, else_val) {
            (Val::Int(a), Val::Int(b)) => {
                let out = LinExpr::var(self.solver.fresh_int());
                self.solver.assert(BoolExpr::implies(guard.clone(), BoolExpr::eq_lin(&out, &a)));
                self.solver.assert(BoolExpr::implies(BoolExpr::not(guard.clone()), BoolExpr::eq_lin(&out, &b)));
                Val::Int(out)
            }
            (a, b) => {
                let out = BoolExpr::Var(self.solver.fresh_bool());
                self.solver.assert(BoolExpr::implies(guard.clone(), iff(out.clone(), a.into_bool())));
                self.solver.assert(BoolExpr::implies(BoolExpr::not(guard.clone()), iff(out.clone(), b.into_bool())));
                Val::Bool(out)
            }
        }
    }

    /// Replaces a compound guard by a fresh variable so nested writes stay small.
    fn name_guard(&mut self, guard: BoolExpr) -> BoolExpr {
        let var = BoolExpr::Var(self.solver.fresh_bool());
        self.solver.assert(iff(var.clone(), guard));
        var
    }

    /// Allocates an environment value on the first run and returns the same one on replays.
    fn read_environment(&mut self, alloc: impl FnOnce(&mut Self) -> Binding) -> Binding {
        if let Some(cursor) = self.replay_cursor {
            if let Some(binding) = self.environment_reads.get(cursor).cloned() {
                self.replay_cursor = Some(cursor + 1);
                return binding;
            }
        }
        let binding = alloc(self);
        self.environment_reads.push(binding.clone());
        binding
    }

    /* ---- Rows ---- */

    /// A row that exists before the flow runs: any row of R, possibly one already bound.
    fn alloc_existing_row(&mut self, ridx: usize, name: &str) -> usize {
        let id = self.fresh_row_label(ridx);
        self.alloc_handle(ridx, name, id, false)
    }

    /// Row ids are labels, not database keys: the n-th handle of a type gets an id in `0..=n`
    /// (one of the earlier labels, or a new one). That still allows every aliasing partition,
    /// but keeps the integer search tiny; unbounded ids make the solver split on the order of
    /// every pair of rows.
    fn fresh_row_label(&mut self, ridx: usize) -> LinExpr {
        let earlier = self.tracked_handles(ridx, self.rows.len()).len();
        let v = self.solver.fresh_int();
        Verifier::assert_domain(&mut self.solver, v, earlier + 1);
        LinExpr::var(v)
    }

    /// A handle for the row with id `id`. Its pre-state agrees with every earlier handle of the
    /// same id and satisfies the rules; its current values are those of an earlier handle with
    /// the same id, or else the pre-state (as changed by loop havocs).
    fn alloc_handle(&mut self, ridx: usize, name: &str, id: LinExpr, detached: bool) -> usize {
        let pre = self.fresh_row(ridx, name, id, detached);
        let earlier = self.tracked_handles(ridx, self.rows.len());
        let idx = self.rows.len();
        self.rows.push(pre.clone());
        self.pre_rows.push(pre.clone());
        for &h in &earlier {
            let same_row = self.ids_equal(h, idx);
            let same_pre = values_equal(&self.pre_rows[h], &pre, false);
            self.solver.assert(BoolExpr::implies(same_row, same_pre));
        }
        if self.type_epoch[ridx] > 0 {
            let untouched = self.untouched_row_values(idx);
            if earlier.is_empty() {
                self.rows[idx] = untouched;
            } else {
                let current = self.fresh_row(ridx, name, pre.id.clone(), detached);
                let mut is_other_row = Vec::new();
                for &h in &earlier {
                    let same_row = self.ids_equal(h, idx);
                    let same_values = values_equal(&self.rows[h], &current, true);
                    self.solver.assert(BoolExpr::implies(same_row.clone(), same_values));
                    is_other_row.push(BoolExpr::not(same_row));
                }
                let untouched_values = values_equal(&untouched, &current, true);
                self.solver.assert(BoolExpr::implies(BoolExpr::and(is_other_row), untouched_values));
                self.rows[idx] = current;
            }
        }
        self.assume_rules_on_pre_state(idx);
        idx
    }

    /// The current values of a row no earlier handle denotes: its pre-state, except cells a
    /// loop havocked (which still satisfy the row-local rules, see `exec_loop`).
    fn untouched_row_values(&mut self, idx: usize) -> SymRow {
        let ridx = self.rows[idx].ridx;
        let mut values = self.pre_rows[idx].clone();
        let havocs: Vec<(Vec<Slot>, BoolExpr)> = self
            .loop_havocs
            .iter()
            .filter(|(t, _, _)| *t == ridx)
            .map(|(_, cells, g)| (cells.clone(), g.clone()))
            .collect();
        if havocs.is_empty() {
            return values;
        }
        for (cells, loop_guard) in havocs {
            for slot in cells {
                let Some(old) = slot_value(&values, slot) else { continue };
                let unknown = self.fresh_like(&old);
                let merged = self.ite(&loop_guard, unknown, old);
                set_slot_value(&mut values, slot, merged);
            }
        }
        let scratch = self.rows.len();
        self.rows.push(SymRow { detached: true, ..values.clone() });
        self.pre_rows.push(SymRow { detached: true, ..values.clone() });
        self.assume_row_local_rules(scratch, &BoolExpr::True);
        values
    }

    /// A row created by the flow: a new id, the initial state, and unspecified fields holding
    /// values some valid row could have.
    fn alloc_created_row(&mut self, ridx: usize, name: &str, guard: &BoolExpr) -> usize {
        // A label above every earlier label (see `fresh_row_label`), so distinct from those rows;
        // rows reached through references carry arbitrary ids and need an explicit `!=`.
        let earlier = self.tracked_handles(ridx, self.rows.len());
        let id = LinExpr::constant(earlier.len() as i64);
        let mut row = self.fresh_row(ridx, name, id, false);
        for h in earlier.into_iter().filter(|&h| self.rows[h].by_reference) {
            self.solver.assert(BoolExpr::neq_lin(&self.rows[h].id, &row.id));
        }
        row.created = true;
        row.touched = true;
        let idx = self.rows.len();
        self.rows.push(row.clone());
        self.pre_rows.push(row);
        self.assume_rules_on_pre_state(idx);
        self.note_mutated(ridx);
        self.rows[idx].alive = guard.clone();
        if let Some(initial) = self.verifier.spec.resources[ridx].initial_state_idx {
            self.rows[idx].state = Some(LinExpr::constant(initial as i64));
        }
        idx
    }

    /// A detached row with fresh values (not related to any handle), e.g. a concurrent version.
    fn alloc_scratch_values(&mut self, ridx: usize, name: &str, id: LinExpr) -> usize {
        let row = self.fresh_row(ridx, name, id, true);
        self.rows.push(row.clone());
        self.pre_rows.push(row);
        self.rows.len() - 1
    }

    /// A witness for "some row of R" at a checkpoint (see `check_rule_on`).
    fn alloc_witness(&mut self, ridx: usize) -> usize {
        let id = self.fresh_row_label(ridx);
        let name = format!("some {}", self.verifier.spec.resources[ridx].name);
        self.alloc_handle(ridx, &name, id, true)
    }

    fn fresh_row(&mut self, ridx: usize, name: &str, id: LinExpr, detached: bool) -> SymRow {
        let res = &self.verifier.spec.resources[ridx];
        let state = if res.states.is_empty() {
            None
        } else {
            let v = self.solver.fresh_int();
            Verifier::assert_domain(&mut self.solver, v, res.states.len());
            Some(LinExpr::var(v))
        };
        let field_types: Vec<ValueType> = res.fields.iter().map(|f| f.ty.clone()).collect();
        let fields = field_types.iter().map(|ty| self.fresh_value(ty)).collect();
        SymRow {
            ridx,
            name: name.to_string(),
            id,
            alive: BoolExpr::True,
            state,
            fields,
            created: false,
            touched: false,
            by_reference: false,
            detached,
        }
    }

    /// Pre-existing rows are valid: assume every rule of the type on the pre-state values.
    fn assume_rules_on_pre_state(&mut self, row: usize) {
        if self.assumption_depth >= MAX_ASSUMPTION_DEPTH {
            return;
        }
        self.assumption_depth += 1;
        let rules = self.rules;
        let ridx = self.rows[row].ridx;
        for rule in rules.iter().filter(|r| r.ridx == ridx) {
            let saved = (self.reading_pre_state, self.tracking_reads);
            self.reading_pre_state = true;
            self.tracking_reads = false;
            let holds = self.eval_rule_on_row(rule, row);
            (self.reading_pre_state, self.tracking_reads) = saved;
            self.solver.assert(holds);
        }
        self.assumption_depth -= 1;
    }

    /// `when && alive -> rules(row)` for the rules that only read the row itself.
    fn assume_row_local_rules(&mut self, row: usize, when: &BoolExpr) {
        let holds = self.row_local_rules_hold(row);
        let alive = self.rows[row].alive.clone();
        self.solver.assert(BoolExpr::implies(BoolExpr::and(vec![when.clone(), alive]), holds));
    }

    /// The row-local rules of the row's type on its current values.
    fn row_local_rules_hold(&mut self, row: usize) -> BoolExpr {
        let rules = self.rules;
        let ridx = self.rows[row].ridx;
        let mut holds = Vec::new();
        for rule in rules.iter().filter(|r| r.ridx == ridx && r.row_local) {
            holds.push(self.eval_rule_on_current(rule, row));
        }
        BoolExpr::and(holds)
    }

    /// For each selected rule, asks whether `guard && alive && !rule(row)` is satisfiable on the
    /// current state under the assumptions so far, for every row that can violate it: each
    /// handle the flow changed, and (for rules reading other rows) one row no handle denotes.
    /// A single witness that may alias any handle would also do, but the solver then has to
    /// case-split over all aliasings in one query, which is far slower than one query per row.
    fn check_rules_now(
        &mut self,
        checkpoint: Checkpoint,
        guard: &BoolExpr,
        loc: SrcLoc,
        select: impl Fn(&InvariantRule) -> bool,
    ) {
        let rules = self.rules;
        for (rule_idx, rule) in rules.iter().enumerate().filter(|(_, r)| select(r)) {
            for row in self.tracked_handles(rule.ridx, self.rows.len()) {
                // An unchanged row keeps its valid pre-state, unless the rule reads other rows.
                if self.rows[row].touched || !rule.row_local {
                    self.check_rule_on(rule_idx, Some(row), checkpoint, guard, loc);
                }
            }
            if !rule.row_local {
                self.check_rule_on(rule_idx, None, checkpoint, guard, loc);
            }
        }
    }

    /// One rule check on `row`, or on a fresh row distinct from every handle when `None`. Runs
    /// in its own solver scope; everything allocated meanwhile is rolled back afterwards.
    fn check_rule_on(
        &mut self,
        rule_idx: usize,
        row: Option<usize>,
        checkpoint: Checkpoint,
        guard: &BoolExpr,
        loc: SrcLoc,
    ) {
        let rule = &self.rules[rule_idx];
        let rows_len = self.rows.len();
        let applications_len = self.static_applications.len();
        let quantifiers_len = self.quantifier_values.len();
        let same_row_len = self.same_row_vars.len();
        self.solver.push();
        for a in self.assumptions.clone() {
            self.solver.assert(a);
        }
        let checked = match row {
            Some(row) => row,
            None => {
                let witness = self.alloc_witness(rule.ridx);
                for h in self.tracked_handles(rule.ridx, witness) {
                    let same = self.ids_equal(h, witness);
                    self.solver.assert(BoolExpr::not(same));
                }
                witness
            }
        };
        let holds = self.eval_rule_on_current(rule, checked);
        let alive = self.rows[checked].alive.clone();
        self.solver.assert(BoolExpr::and(vec![guard.clone(), alive, BoolExpr::not(holds)]));
        self.rule_checks.push(RuleCheck {
            rule: rule_idx,
            checkpoint,
            loc,
            result: self.solver.check_sat(),
            row_before: self.pre_rows[checked].clone(),
            row_at_check: self.rows[checked].clone(),
            hit: row,
        });
        // The solver scope reuses the variable numbers, so nothing made inside may survive.
        self.solver.pop();
        self.rows.truncate(rows_len);
        self.pre_rows.truncate(rows_len);
        self.static_applications.truncate(applications_len);
        self.quantifier_values.truncate(quantifiers_len);
        self.same_row_vars.truncate(same_row_len);
    }

    fn eval_rule_on_current(&mut self, rule: &InvariantRule, row: usize) -> BoolExpr {
        let saved = (self.reading_pre_state, self.tracking_reads);
        self.reading_pre_state = false;
        self.tracking_reads = false;
        let holds = self.eval_rule_on_row(rule, row);
        (self.reading_pre_state, self.tracking_reads) = saved;
        holds
    }

    fn eval_rule_on_row(&mut self, rule: &InvariantRule, row: usize) -> BoolExpr {
        self.bindings.push((rule.var.clone(), Binding::Row(row)));
        let holds = self.eval(&rule.body).into_bool();
        self.bindings.pop();
        holds
    }

    /// Handles of type `ridx` below `limit` that follow writes (not witnesses or scratch rows).
    fn tracked_handles(&self, ridx: usize, limit: usize) -> Vec<usize> {
        (0..limit).filter(|&h| self.rows[h].ridx == ridx && !self.rows[h].detached).collect()
    }

    /// "Handles `a` and `b` are the same row", as one boolean per pair: the many implications
    /// guarded by it then share a single literal instead of repeating the integer equality.
    fn ids_equal(&mut self, a: usize, b: usize) -> BoolExpr {
        let (x, y) = (&self.rows[a].id, &self.rows[b].id);
        if a == b || x == y {
            return BoolExpr::True;
        }
        if x.terms.is_empty() && y.terms.is_empty() {
            return BoolExpr::False;
        }
        let pair = (a.min(b), a.max(b));
        if let Some((_, same)) = self.same_row_vars.iter().find(|(p, _)| *p == pair) {
            return same.clone();
        }
        let equal = BoolExpr::eq_lin(x, y);
        let same = BoolExpr::Var(self.solver.fresh_bool());
        self.solver.assert(iff(same.clone(), equal));
        self.same_row_vars.push((pair, same.clone()));
        same
    }

    /// A created row is asserted distinct from every handle that existed before it.
    fn known_distinct(&self, a: usize, b: usize) -> bool {
        let (earlier, later) = if a < b { (a, b) } else { (b, a) };
        earlier != later && self.rows[later].created && !self.rows[earlier].detached
    }

    fn cell(&self, row: usize, slot: Slot) -> Option<Val> {
        slot_value(&self.rows[row], slot)
    }

    fn set_cell(&mut self, row: usize, slot: Slot, value: Val) {
        set_slot_value(&mut self.rows[row], slot, value);
    }

    /// The state and field cells of a type (everything a concurrent flow can change).
    fn value_slots(&self, ridx: usize) -> Vec<Slot> {
        let res = &self.verifier.spec.resources[ridx];
        let state = (!res.states.is_empty()).then_some(Slot::State);
        state.into_iter().chain((0..res.fields.len()).map(Slot::Field)).collect()
    }

    fn note_changed(&mut self, ridx: usize) {
        self.type_epoch[ridx] += 1;
    }

    fn note_mutated(&mut self, ridx: usize) {
        self.note_changed(ridx);
        if !self.mutated_types.contains(&ridx) {
            self.mutated_types.push(ridx);
        }
    }

    fn fresh_value(&mut self, ty: &ValueType) -> Val {
        match ty {
            ValueType::Bool => Val::Bool(BoolExpr::Var(self.solver.fresh_bool())),
            _ => Val::Int(LinExpr::var(self.solver.fresh_int())),
        }
    }

    fn fresh_like(&mut self, val: &Val) -> Val {
        match val {
            Val::Bool(_) => Val::Bool(BoolExpr::Var(self.solver.fresh_bool())),
            Val::Int(_) => Val::Int(LinExpr::var(self.solver.fresh_int())),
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

    /// `None` addresses `.state`.
    fn field_slot(&self, ridx: usize, field_name: &str) -> Option<usize> {
        if field_name == "state" {
            return None;
        }
        let res = &self.verifier.spec.resources[ridx];
        res.fields.iter().position(|f| f.name == field_name)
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
                    Some(Binding::Row(r)) => Val::Int(self.rows[r].id.clone()),
                    Some(Binding::Scalar(v)) => v,
                    None => self.fresh_value(&e.ty),
                }
            }
            ExprKind::Field { target, field_idx, res_idx, .. } => {
                let Some(row) = self.target_row(target, *res_idx) else { return self.fresh_value(&e.ty) };
                if self.tracking_reads && !self.read_rows.contains(&row) {
                    self.read_rows.push(row);
                }
                let values = if self.reading_pre_state { &self.pre_rows[row] } else { &self.rows[row] };
                match field_idx {
                    Some(f) => values.fields[*f].clone(),
                    None => match values.state.clone() {
                        Some(st) => Val::Int(st),
                        None => self.fresh_value(&e.ty),
                    },
                }
            }
            ExprKind::RelCall { arg0, arg1, rel_idx: Some(rel), .. } => {
                let args = vec![self.eval(arg0).into_int(), self.eval(arg1).into_int()];
                Val::Bool(self.static_application((false, *rel), args))
            }
            ExprKind::InGroup { actor, group_idx: Some(group), .. } => {
                let args = vec![self.eval(actor).into_int()];
                Val::Bool(self.static_application((true, *group), args))
            }
            ExprKind::RelCall { .. } | ExprKind::InGroup { .. } => Val::Bool(BoolExpr::Var(self.solver.fresh_bool())),
            ExprKind::Quant { .. } => Val::Bool(self.quantifier_value(e)),
            ExprKind::Unary { op, operand } => {
                let v = self.eval(operand);
                match op {
                    UnaryOp::Not => Val::Bool(BoolExpr::not(v.into_bool())),
                    UnaryOp::Neg => Val::Int(v.into_int().neg()),
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let l = self.eval(lhs);
                let r = self.eval(rhs);
                self.eval_binary(e, *op, lhs, rhs, l, r)
            }
        }
    }

    /// The handle a field access reads: a bound row, or the row a reference value points to.
    fn target_row(&mut self, target: &Expr, res_idx: Option<usize>) -> Option<usize> {
        if let ExprKind::Ident { name, .. } = &target.kind {
            if let Some(row) = self.lookup_row(name) {
                return Some(row);
            }
        }
        let ridx = res_idx?;
        let id = self.eval(target).into_int();
        Some(self.referenced_row(ridx, id))
    }

    /// The handle for the row with id `id`, reusing one whose id is the same expression.
    fn referenced_row(&mut self, ridx: usize, id: LinExpr) -> usize {
        let existing = (0..self.rows.len()).find(|&h| {
            let r = &self.rows[h];
            r.ridx == ridx && !r.detached && r.id == id
        });
        if let Some(row) = existing {
            return row;
        }
        let name = format!("referenced {}", self.verifier.spec.resources[ridx].name);
        let row = self.alloc_handle(ridx, &name, id, false);
        self.rows[row].by_reference = true;
        self.pre_rows[row].by_reference = true;
        row
    }

    /// A relation or group membership: unknown, but the same for equal arguments.
    fn static_application(&mut self, function: (bool, usize), args: Vec<LinExpr>) -> BoolExpr {
        if let Some(app) = self.static_applications.iter().find(|a| a.function == function && a.args == args) {
            return app.holds.clone();
        }
        let holds = match (function, args.as_slice()) {
            ((true, group), [actor]) => self.known_system_membership(group, actor),
            _ => None,
        }
        .unwrap_or_else(|| BoolExpr::Var(self.solver.fresh_bool()));
        for app in self.static_applications.iter().filter(|a| a.function == function) {
            let same_args = BoolExpr::and(args.iter().zip(&app.args).map(|(x, y)| BoolExpr::eq_lin(x, y)).collect());
            self.solver.assert(BoolExpr::implies(same_args, iff(holds.clone(), app.holds.clone())));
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

    /// Quantifiers in flow conditions are not expanded, but one quantifier over unchanged rows
    /// and the same free values always has the same (unknown) truth value.
    fn quantifier_value(&mut self, e: &Expr) -> BoolExpr {
        let mut read_types = Vec::new();
        collect_read_types(e, &mut read_types);
        let mut free_names = Vec::new();
        collect_idents(e, &mut free_names);
        let mut key = format!("{:p}", e);
        for t in read_types {
            key.push_str(&format!("|{}@{}", t, self.type_epoch[t]));
        }
        for name in free_names {
            match self.lookup(&name) {
                Some(Binding::Row(r)) => key.push_str(&format!("|{}={:?}", name, self.rows[*r].id)),
                Some(Binding::Scalar(Val::Int(v))) => key.push_str(&format!("|{}={:?}", name, v)),
                Some(Binding::Scalar(Val::Bool(v))) => key.push_str(&format!("|{}={:?}", name, v)),
                None => {}
            }
        }
        if let Some((_, value)) = self.quantifier_values.iter().find(|(k, _)| *k == key) {
            return value.clone();
        }
        let value = BoolExpr::Var(self.solver.fresh_bool());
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
                    Val::Int(LinExpr::var(self.solver.fresh_int()))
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

/// Resource types whose rows `e` reads (field targets and quantified types).
pub(super) fn collect_read_types(e: &Expr, out: &mut Vec<usize>) {
    let add = |t: Option<usize>, out: &mut Vec<usize>| {
        if let Some(t) = t {
            if !out.contains(&t) {
                out.push(t);
            }
        }
    };
    match &e.kind {
        ExprKind::Field { target, res_idx, .. } => {
            add(*res_idx, out);
            collect_read_types(target, out);
        }
        ExprKind::Quant { res_idx, body, .. } => {
            add(*res_idx, out);
            collect_read_types(body, out);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_read_types(arg0, out);
            collect_read_types(arg1, out);
        }
        ExprKind::InGroup { actor, .. } => collect_read_types(actor, out),
        ExprKind::Unary { operand, .. } => collect_read_types(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_read_types(lhs, out);
            collect_read_types(rhs, out);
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

fn dedup(items: impl Iterator<Item = usize>) -> Vec<usize> {
    let mut out = Vec::new();
    for item in items {
        if !out.contains(&item) {
            out.push(item);
        }
    }
    out
}

fn slot_value(row: &SymRow, slot: Slot) -> Option<Val> {
    match slot {
        Slot::State => row.state.clone().map(Val::Int),
        Slot::Field(f) => row.fields.get(f).cloned(),
        Slot::Alive => Some(Val::Bool(row.alive.clone())),
    }
}

fn set_slot_value(row: &mut SymRow, slot: Slot, value: Val) {
    match slot {
        Slot::State => row.state = Some(value.into_int()),
        Slot::Field(f) => row.fields[f] = value,
        Slot::Alive => row.alive = value.into_bool(),
    }
}

/// Every state/field cell (and `alive` when asked) of two rows of one type is equal.
fn values_equal(a: &SymRow, b: &SymRow, with_alive: bool) -> BoolExpr {
    let mut eqs = Vec::new();
    if let (Some(x), Some(y)) = (&a.state, &b.state) {
        eqs.push(BoolExpr::eq_lin(x, y));
    }
    for (x, y) in a.fields.iter().zip(&b.fields) {
        eqs.push(val_equal(x, y));
    }
    if with_alive {
        eqs.push(iff(a.alive.clone(), b.alive.clone()));
    }
    BoolExpr::and(eqs)
}

/// Named systems as actor values; generic actors are unconstrained integers.
fn system_actor_value(system_idx: usize) -> i64 {
    -1 - system_idx as i64
}

pub(super) fn iff(a: BoolExpr, b: BoolExpr) -> BoolExpr {
    BoolExpr::and(vec![BoolExpr::implies(a.clone(), b.clone()), BoolExpr::implies(b, a)])
}

pub(super) fn val_equal(a: &Val, b: &Val) -> BoolExpr {
    match (a, b) {
        (Val::Int(x), Val::Int(y)) => BoolExpr::eq_lin(x, y),
        (x, y) => iff(x.clone().into_bool(), y.clone().into_bool()),
    }
}

/// JSON snapshot `{"state":..., field: value, ...}` of a row under a model.
pub(super) fn fmt_row_snapshot(m: &Model, res: &ResourceDecl, row: &SymRow) -> String {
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
