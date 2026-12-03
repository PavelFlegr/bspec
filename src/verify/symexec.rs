//! Symbolic execution of one flow body (action branch or event handler) for the unbounded
//! per-row checks: invariant preservation, dead branches, idempotency and liveness edges.
//!
//! Every resource row the flow touches (parameters, queried/looped/created/upserted rows,
//! rows returned by calls) is a Skolem constant: "some row of R". Pre-existing rows are
//! assumed to satisfy the single-resource rules. `if`/`else` is encoded with path guards
//! (`guard -> new value`, `!guard -> old value`) instead of enumerating paths, so the
//! encoding stays linear in the size of the body and no path is ever dropped.

use super::{Val, Verifier};
use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, Model, Solver};

/// A `forall v: R => body(v)` rule whose body only mentions `v` (checkable row by row).
pub(super) struct RowRule {
    pub name: String,
    pub var: String,
    pub ridx: usize,
    pub body: Expr,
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

#[derive(Clone)]
enum Binding {
    Row(usize),
    Scalar(Val),
}

pub(super) struct SymExec<'v, 'a> {
    verifier: &'v Verifier<'a>,
    rules: &'v [RowRule],
    pub solver: Solver,
    /// Row values at the moment each row was bound (the pre-state for existing rows).
    pub pre_rows: Vec<SymRow>,
    pub rows: Vec<SymRow>,
    /// `guard -> cond` for every `assume` (kept apart so checks can use a prefix of them).
    pub assumptions: Vec<BoolExpr>,
    pub writes: Vec<FieldWrite>,
    pub state_writes: Vec<StateWrite>,
    pub if_points: Vec<IfPoint>,
    bindings: Vec<(String, Binding)>,
    /// Values read from the environment (queries, call results, loop rows) in run order,
    /// so a second run of the same body (idempotency) sees the same rows and results.
    environment_reads: Vec<Binding>,
    replay_cursor: Option<usize>,
    /// A non-linear product was replaced by an unknown value: models may be spurious.
    pub saw_nonlinear: bool,
}

impl<'v, 'a> SymExec<'v, 'a> {
    pub fn new(verifier: &'v Verifier<'a>, rules: &'v [RowRule]) -> Self {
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
            bindings: Vec::new(),
            environment_reads: Vec::new(),
            replay_cursor: None,
            saw_nonlinear: false,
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
        self.exec_block(&flow.body, &BoolExpr::True);
        self.bindings.truncate(params_len);
    }

    pub fn assert_all_assumptions(&mut self) {
        for a in self.assumptions.clone() {
            self.solver.assert(a);
        }
    }

    /// The rule body evaluated on the current values of `row`.
    pub fn eval_rule_on_row(&mut self, rule: &RowRule, row: usize) -> BoolExpr {
        self.bindings.push((rule.var.clone(), Binding::Row(row)));
        let holds = self.eval(&rule.body).into_bool();
        self.bindings.pop();
        holds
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
                let field = self.field_slot(row, field_name);
                if field.is_none() {
                    let before = self.rows[row].state.clone().unwrap_or(LinExpr::constant(0));
                    self.state_writes.push(StateWrite {
                        row,
                        guard: guard.clone(),
                        before,
                        after: new_value.clone().into_int(),
                    });
                }
                self.write(row, field, new_value, guard);
                self.writes.push(FieldWrite { row, field, loc: st.loc });
            }
            StmtKind::Create { var_name, res_name, fields } => {
                let Some(ridx) = self.resource_idx(res_name) else { return };
                let name = var_name.clone().unwrap_or_else(|| format!("new {}", res_name));
                // Unspecified fields take some value a valid row could have; the rules are
                // then checked over the initializer values and the initial state.
                let row = self.alloc_existing_row(ridx, &name);
                self.rows[row].created = true;
                self.rows[row].alive = guard.clone();
                if let Some(initial) = self.verifier.spec.resources[ridx].initial_state_idx {
                    self.rows[row].state = Some(LinExpr::constant(initial as i64));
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
                // Either an existing row is updated or a new one starts in the initial state
                // (on a repeated run the row certainly exists already).
                if first_run {
                    if let Some(initial) = self.verifier.spec.resources[ridx].initial_state_idx {
                        let is_new = BoolExpr::and(vec![guard.clone(), BoolExpr::Var(self.solver.fresh_bool())]);
                        self.write(row, None, Val::Int(LinExpr::constant(initial as i64)), &is_new);
                    }
                }
                self.apply_initializers(row, fields, guard, st.loc);
                self.bind_optional(var_name, Binding::Row(row));
            }
            StmtKind::Delete { target_name, by_key: None } => {
                if let Some(row) = self.lookup_row(target_name) {
                    let alive = self.rows[row].alive.clone();
                    self.rows[row].alive = BoolExpr::and(vec![alive, BoolExpr::not(guard.clone())]);
                }
            }
            StmtKind::Delete { by_key: Some(_), .. } => {}
            StmtKind::Query { var_name, res_name, .. } => {
                let (Some(v), Some(ridx)) = (var_name, self.resource_idx(res_name)) else { return };
                let binding = self.read_environment(|ex| Binding::Row(ex.alloc_existing_row(ridx, v)));
                self.bindings.push((v.clone(), binding));
            }
            StmtKind::LetCall { var_name, callee, .. } => {
                let return_type = self
                    .verifier
                    .spec
                    .actions
                    .iter()
                    .find(|a| a.name == *callee)
                    .and_then(|a| a.return_type.clone())
                    .unwrap_or(ValueType::Int);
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
            StmtKind::Tx { body, .. } => self.exec_block(body, guard),
            StmtKind::ForQuery { var_name, res_name, body, .. } => {
                let Some(ridx) = self.resource_idx(res_name) else { return };
                // One representative iteration on an arbitrary row; the query may also be empty.
                let row = self.read_environment(|ex| Binding::Row(ex.alloc_existing_row(ridx, var_name)));
                let Binding::Scalar(Val::Bool(loop_runs)) =
                    self.read_environment(|ex| Binding::Scalar(Val::Bool(BoolExpr::Var(ex.solver.fresh_bool()))))
                else {
                    return;
                };
                let body_guard = self.name_guard(BoolExpr::and(vec![guard.clone(), loop_runs]));
                let saved = self.bindings.len();
                self.bindings.push((var_name.clone(), row));
                self.exec_block(body, &body_guard);
                self.bindings.truncate(saved);
            }
        }
    }

    fn exec_scoped(&mut self, stmts: &[Stmt], guard: &BoolExpr) {
        let saved = self.bindings.len();
        self.exec_block(stmts, guard);
        self.bindings.truncate(saved);
    }

    fn apply_initializers(&mut self, row: usize, fields: &[(String, Expr)], guard: &BoolExpr, loc: SrcLoc) {
        for (fname, value) in fields {
            let new_value = self.eval(value);
            let field = self.field_slot(row, fname);
            self.write(row, field, new_value, guard);
            self.writes.push(FieldWrite { row, field, loc });
        }
    }

    fn bind_optional(&mut self, var_name: &Option<String>, binding: Binding) {
        if let Some(v) = var_name {
            self.bindings.push((v.clone(), binding));
        }
    }

    /// `row.field = guard ? new_value : old value`.
    fn write(&mut self, row: usize, field: Option<usize>, new_value: Val, guard: &BoolExpr) {
        let old = match field {
            None => match &self.rows[row].state {
                Some(st) => Val::Int(st.clone()),
                None => return,
            },
            Some(f) => self.rows[row].fields[f].clone(),
        };
        let merged = self.ite(guard, new_value, old);
        match field {
            None => self.rows[row].state = Some(merged.into_int()),
            Some(f) => self.rows[row].fields[f] = merged,
        }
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

    /// A row that exists before the flow runs, so every row rule holds on it.
    fn alloc_existing_row(&mut self, ridx: usize, name: &str) -> usize {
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
        let row = SymRow {
            ridx,
            name: name.to_string(),
            id: LinExpr::var(self.solver.fresh_int()),
            alive: BoolExpr::True,
            state,
            fields,
            created: false,
        };
        // Rows are modelled independently (no aliasing), so distinct row variables are distinct rows.
        for other in self.rows.iter().filter(|r| r.ridx == ridx) {
            self.solver.assert(BoolExpr::neq_lin(&other.id, &row.id));
        }
        self.rows.push(row.clone());
        self.pre_rows.push(row);
        let idx = self.rows.len() - 1;
        let rules = self.rules;
        for rule in rules.iter().filter(|r| r.ridx == ridx) {
            let holds = self.eval_rule_on_row(rule, idx);
            self.solver.assert(holds);
        }
        idx
    }

    fn fresh_value(&mut self, ty: &ValueType) -> Val {
        match ty {
            ValueType::Bool => Val::Bool(BoolExpr::Var(self.solver.fresh_bool())),
            _ => Val::Int(LinExpr::var(self.solver.fresh_int())),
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

    /// `None` addresses `.state`.
    fn field_slot(&self, row: usize, field_name: &str) -> Option<usize> {
        if field_name == "state" {
            return None;
        }
        let res = &self.verifier.spec.resources[self.rows[row].ridx];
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
            ExprKind::Field { target, field_idx, .. } => {
                let row = match &target.kind {
                    ExprKind::Ident { name, .. } => self.lookup_row(name),
                    _ => None,
                };
                match (row, field_idx) {
                    (Some(r), Some(f)) => self.rows[r].fields[*f].clone(),
                    (Some(r), None) if self.rows[r].state.is_some() => Val::Int(self.rows[r].state.clone().unwrap()),
                    // Rows reached through reference fields are not tracked: any value is possible.
                    _ => self.fresh_value(&e.ty),
                }
            }
            // Relations, group membership and nested quantifiers are not modelled per row:
            // treat their truth value as unknown rather than dropping the surrounding condition.
            ExprKind::RelCall { .. } | ExprKind::InGroup { .. } | ExprKind::Quant { .. } => {
                Val::Bool(BoolExpr::Var(self.solver.fresh_bool()))
            }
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
