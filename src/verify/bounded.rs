//! Bounded-scope SMT encoding (Checks 1–3) and exact model evaluation:
//! global rule satisfiability, action contract & permission checks, event state reachability,
//! and action-call / event-spawn cycle detection.

use super::{collect_all_cycles, json_escape_str, walk_stmts, Verifier};
use crate::ast::*;
use crate::smt::{BoolExpr, I256, LinExpr, Model, SatResult, Solver};

/// Upper bound on the argument aliasings one permission check enumerates (one SMT query
/// each, ~0.1 ms): beyond it the check falls back to symbolic rows.
pub(super) const MAX_ROW_ASSIGNMENTS: usize = 2048;

#[derive(Clone)]
pub(super) struct ResVars {
    pub exists: Vec<BoolExpr>,
    pub state: Vec<LinExpr>,
    pub fields: Vec<Vec<Val>>,
}

#[derive(Clone)]
pub(super) enum Val {
    Bool(BoolExpr),
    Int(LinExpr),
}

impl Val {
    pub fn into_bool(self) -> BoolExpr {
        match self {
            Val::Bool(b) => b,
            Val::Int(_) => unreachable!("expected bool value"),
        }
    }

    pub fn into_int(self) -> LinExpr {
        match self {
            Val::Int(l) => l,
            Val::Bool(_) => unreachable!("expected int value"),
        }
    }
}

pub(super) struct Env {
    pub vars: Vec<(String, Val)>,
}

impl Env {
    pub fn new() -> Self {
        Self { vars: Vec::new() }
    }

    pub fn push(&mut self, name: &str, val: Val) {
        self.vars.push((name.to_string(), val));
    }

    pub fn lookup(&self, name: &str) -> Val {
        self.vars
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone())
            .expect("variable resolved by sema")
    }
}

impl<'a> Verifier<'a> {
    pub(super) fn alloc_res_vars(
        solver: &mut Solver,
        r: &ResourceDecl,
        scope: usize,
        actor_count: usize,
    ) -> ResVars {
        let exists: Vec<BoolExpr> = (0..scope).map(|_| BoolExpr::Var(solver.fresh_bool())).collect();
        let state: Vec<LinExpr> = if !r.states.is_empty() {
            (0..scope)
                .map(|_| {
                    let v = solver.fresh_int();
                    Self::assert_domain(solver, v, r.states.len());
                    LinExpr::var(v)
                })
                .collect()
        } else {
            Vec::new()
        };

        let mut fields = Vec::with_capacity(r.fields.len());
        for f in &r.fields {
            let mut fvars = Vec::with_capacity(scope);
            for _ in 0..scope {
                match f.ty {
                    ValueType::Bool => fvars.push(Val::Bool(BoolExpr::Var(solver.fresh_bool()))),
                    ValueType::Actor => {
                        let v = solver.fresh_int();
                        Self::assert_domain(solver, v, actor_count);
                        fvars.push(Val::Int(LinExpr::var(v)));
                    }
                    ValueType::Resource { .. } => {
                        let v = solver.fresh_int();
                        Self::assert_domain(solver, v, scope);
                        fvars.push(Val::Int(LinExpr::var(v)));
                    }
                    _ => fvars.push(Val::Int(LinExpr::var(solver.fresh_int()))),
                }
            }
            fields.push(fvars);
        }

        ResVars { exists, state, fields }
    }

    pub(super) fn assert_domain(solver: &mut Solver, var: usize, count: usize) {
        let vx = LinExpr::var(var);
        solver.assert(BoolExpr::ge(&vx, &LinExpr::constant(0)));
        solver.assert(BoolExpr::le(&vx, &LinExpr::constant((count - 1) as i64)));
    }

    /// Checks that the rules admit a state with at least one row of every resource. On a
    /// contradiction, reports it at the first rule that cannot hold together with the rules
    /// declared before it and returns the length of the satisfiable prefix `0..culprit`.
    pub(super) fn check_rules_satisfiable(&mut self, rule_exprs: &[BoolExpr]) -> usize {
        let first_rule_loc = self.spec.rules.first().map_or(SrcLoc { line: 1, col: 1, file: 0 }, |r| r.loc);
        self.solver.push();
        self.assert_some_row_of_every_resource();
        self.solver.push();
        for rule_expr in rule_exprs {
            self.solver.assert(rule_expr.clone());
        }
        let result = self.solver.check_sat();
        self.solver.pop();
        let mut consistent_prefix = rule_exprs.len();
        match result {
            SatResult::Sat(_) => {}
            SatResult::Unsat => {
                let mut culprit = None;
                for (i, rule_expr) in rule_exprs.iter().enumerate() {
                    self.solver.assert(rule_expr.clone());
                    if matches!(self.solver.check_sat(), SatResult::Unsat) {
                        culprit = Some(i);
                        break;
                    }
                }
                consistent_prefix = culprit.unwrap_or(0);
                let (loc, message) = match culprit {
                    Some(i) => (
                        self.spec.rules[i].loc,
                        format!(
                            "Global rules are mutually contradictory: no valid non-empty state exists once rule '{}' is added to the rules declared before it.",
                            self.spec.rules[i].name
                        ),
                    ),
                    None => (
                        first_rule_loc,
                        "Global rules are mutually contradictory: no valid non-empty state exists.".to_string(),
                    ),
                };
                self.report("RULE_CONTRADICTION", "Rules", None, loc, &message, None);
            }
            SatResult::Unknown => self.report_inconclusive("Rules", None, first_rule_loc, "rule satisfiability"),
        }
        self.solver.pop();
        consistent_prefix
    }

    /// Returns the length of the longest non-contradictory rule prefix without emitting findings
    /// (used when building auxiliary wider-scope verifiers).
    pub(super) fn satisfiable_rule_prefix(&mut self, rule_exprs: &[BoolExpr]) -> usize {
        self.solver.push();
        self.assert_some_row_of_every_resource();
        self.solver.push();
        for rule_expr in rule_exprs {
            self.solver.assert(rule_expr.clone());
        }
        let all_ok = !matches!(self.solver.check_sat(), SatResult::Unsat);
        self.solver.pop();
        let prefix = if all_ok {
            rule_exprs.len()
        } else {
            let mut cut = 0;
            for (i, rule_expr) in rule_exprs.iter().enumerate() {
                self.solver.assert(rule_expr.clone());
                if matches!(self.solver.check_sat(), SatResult::Unsat) {
                    break;
                }
                cut = i + 1;
            }
            cut
        };
        self.solver.pop();
        prefix
    }

    fn assert_some_row_of_every_resource(&mut self) {
        for r in 0..self.spec.resources.len() {
            let ex = self.pre[r].exists[0].clone();
            self.solver.assert(ex);
        }
    }

    /// Whether `rule_exprs` hold together in a state with a row of every resource (see
    /// `rules_satisfiable_at_scope`).
    pub(super) fn rules_hold_in_nonempty_state(&mut self, rule_exprs: &[BoolExpr]) -> SatResult {
        self.solver.push();
        self.assert_some_row_of_every_resource();
        for rule_expr in rule_exprs {
            self.solver.assert(rule_expr.clone());
        }
        let result = self.solver.check_sat();
        self.solver.pop();
        result
    }

    pub(super) fn eval_rule(&mut self, rule_idx: usize) -> BoolExpr {
        let mut env = Env::new();
        let body = &self.spec.rules[rule_idx].body;
        self.eval_expr(&mut env, body).into_bool()
    }

    pub(super) fn eval_projected_state_eq(
        &self,
        origin_layer: usize,
        lhs: &Expr,
        rhs: &Expr,
        a: &LinExpr,
        b: &LinExpr,
    ) -> Option<BoolExpr> {
        let ValueType::State { res_idx } = lhs.ty else {
            return None;
        };
        let (var_lin, target_st) = match (&lhs.kind, &rhs.kind) {
            (_, ExprKind::Ident { state_val_idx: Some(s), .. }) => (a, *s),
            (ExprKind::Ident { state_val_idx: Some(s), .. }, _) => (b, *s),
            _ => return None,
        };
        let res = &self.spec.resources[res_idx];
        let mut matching = vec![target_st];
        for s in 0..res.states.len() {
            if s == target_st || !self.is_strict_descendant_layer(res.state_layer[s], origin_layer) {
                continue;
            }
            if self.state_maps_to(res, s, target_st) {
                matching.push(s);
            }
        }
        if matching.len() == 1 {
            return None;
        }
        Some(BoolExpr::or(
            matching
                .into_iter()
                .map(|s| BoolExpr::eq_lin(var_lin, &LinExpr::constant(s as i64)))
                .collect(),
        ))
    }

    pub(super) fn is_strict_descendant_layer(&self, mut child: usize, ancestor: usize) -> bool {
        let mut steps = 0;
        while let Some(p) = self.spec.layers[child].parent_idx {
            if p == ancestor {
                return true;
            }
            child = p;
            steps += 1;
            if steps > self.spec.layers.len() {
                break;
            }
        }
        false
    }

    pub(super) fn state_maps_to(&self, res: &ResourceDecl, mut st: usize, target: usize) -> bool {
        let mut steps = 0;
        while let Some(p) = res.state_parent_map[st] {
            if p == target {
                return true;
            }
            st = p;
            steps += 1;
            if steps > res.states.len() {
                break;
            }
        }
        false
    }

    pub(super) fn eval_expr(&mut self, env: &mut Env, expr: &Expr) -> Val {
        let scope = self.opts.scope;
        match &expr.kind {
            ExprKind::IntLit(n) => Val::Int(LinExpr::constant(*n)),
            ExprKind::BoolLit(b) => Val::Bool(if *b { BoolExpr::True } else { BoolExpr::False }),
            ExprKind::Ident {
                name,
                state_val_idx,
                system_idx,
                ..
            } => {
                if let Some(sidx) = state_val_idx {
                    Val::Int(LinExpr::constant(*sidx as i64))
                } else if let Some(sys_idx) = system_idx {
                    Val::Int(LinExpr::constant((scope + *sys_idx) as i64))
                } else {
                    env.lookup(name)
                }
            }
            ExprKind::Field {
                target,
                res_idx,
                field_idx,
                ..
            } => {
                let tgt = self.eval_expr(env, target).into_int();
                let ridx = res_idx.expect("resolved res_idx");
                let rv = &self.pre[ridx];
                if tgt.terms.is_empty() {
                    let slot = tgt.constant as usize;
                    return match field_idx {
                        None => Val::Int(rv.state[slot].clone()),
                        Some(fidx) => rv.fields[*fidx][slot].clone(),
                    };
                }
                match field_idx {
                    None => {
                        let state_exprs = rv.state.clone();
                        let out = self.solver.fresh_int();
                        for (i, st) in state_exprs.iter().enumerate() {
                            let cond = BoolExpr::eq_lin(&tgt, &LinExpr::constant(i as i64));
                            let eq = BoolExpr::eq_lin(&LinExpr::var(out), st);
                            self.solver.assert(BoolExpr::implies(cond, eq));
                        }
                        Val::Int(LinExpr::var(out))
                    }
                    Some(fidx) => {
                        let fvals = rv.fields[*fidx].clone();
                        match fvals[0] {
                            Val::Int(_) => {
                                let out = self.solver.fresh_int();
                                for (i, fval) in fvals.iter().enumerate() {
                                    if let Val::Int(ref slot_e) = fval {
                                        let cond = BoolExpr::eq_lin(&tgt, &LinExpr::constant(i as i64));
                                        let eq = BoolExpr::eq_lin(&LinExpr::var(out), slot_e);
                                        self.solver.assert(BoolExpr::implies(cond, eq));
                                    }
                                }
                                Val::Int(LinExpr::var(out))
                            }
                            Val::Bool(_) => {
                                let out = self.solver.fresh_bool();
                                for (i, fval) in fvals.iter().enumerate() {
                                    if let Val::Bool(ref slot_b) = fval {
                                        let cond = BoolExpr::eq_lin(&tgt, &LinExpr::constant(i as i64));
                                        let iff = BoolExpr::and(vec![
                                            BoolExpr::implies(BoolExpr::Var(out), slot_b.clone()),
                                            BoolExpr::implies(slot_b.clone(), BoolExpr::Var(out)),
                                        ]);
                                        self.solver.assert(BoolExpr::implies(cond, iff));
                                    }
                                }
                                Val::Bool(BoolExpr::Var(out))
                            }
                        }
                    }
                }
            }
            ExprKind::RelCall {
                arg0,
                arg1,
                rel_idx,
                ..
            } => {
                let a0 = self.eval_expr(env, arg0).into_int();
                let a1 = self.eval_expr(env, arg1).into_int();
                let ridx = rel_idx.expect("resolved rel_idx");
                if a0.terms.is_empty() && a1.terms.is_empty() {
                    if let Some(&holds) = usize::try_from(a0.constant)
                        .ok()
                        .and_then(|i| self.rel_holds[ridx].get(i))
                        .and_then(|row| usize::try_from(a1.constant).ok().and_then(|j| row.get(j)))
                    {
                        return Val::Bool(BoolExpr::Var(holds));
                    }
                    return Val::Bool(BoolExpr::Var(self.solver.fresh_bool()));
                }
                let mut disj = Vec::new();
                for (i, row) in self.rel_holds[ridx].iter().enumerate() {
                    for (j, &holds) in row.iter().enumerate() {
                        disj.push(BoolExpr::and(vec![
                            BoolExpr::eq_lin(&a0, &LinExpr::constant(i as i64)),
                            BoolExpr::eq_lin(&a1, &LinExpr::constant(j as i64)),
                            BoolExpr::Var(holds),
                        ]));
                    }
                }
                Val::Bool(BoolExpr::or(disj))
            }
            ExprKind::InGroup {
                actor, group_idx, ..
            } => {
                let a = self.eval_expr(env, actor).into_int();
                let gidx = group_idx.expect("resolved group_idx");
                if a.terms.is_empty() {
                    if let Some(&in_grp) = usize::try_from(a.constant)
                        .ok()
                        .and_then(|i| self.actor_in_group[gidx].get(i))
                    {
                        return Val::Bool(BoolExpr::Var(in_grp));
                    }
                    return Val::Bool(BoolExpr::Var(self.solver.fresh_bool()));
                }
                let mut disj = Vec::with_capacity(self.actor_count);
                for i in 0..self.actor_count {
                    disj.push(BoolExpr::and(vec![
                        BoolExpr::eq_lin(&a, &LinExpr::constant(i as i64)),
                        BoolExpr::Var(self.actor_in_group[gidx][i]),
                    ]));
                }
                Val::Bool(BoolExpr::or(disj))
            }
            ExprKind::Unary { op, operand } => {
                let v = self.eval_expr(env, operand);
                match op {
                    UnaryOp::Not => Val::Bool(BoolExpr::not(v.into_bool())),
                    UnaryOp::Neg => Val::Int(v.into_int().neg()),
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let l = self.eval_expr(env, lhs);
                let r = self.eval_expr(env, rhs);
                match op {
                    BinaryOp::Add => Val::Int(l.into_int().add(&r.into_int())),
                    BinaryOp::Sub => Val::Int(l.into_int().sub(&r.into_int())),
                    BinaryOp::Mul => {
                        let li = l.into_int();
                        let ri = r.into_int();
                        if li.terms.is_empty() {
                            Val::Int(ri.scale_by_constant(&li))
                        } else if ri.terms.is_empty() {
                            Val::Int(li.scale_by_constant(&ri))
                        } else {
                            // Sema rejects variable * variable; stay defensive and treat the
                            // product as an unknown value, reported once as INCONCLUSIVE.
                            self.nonlinear_seen.set(true);
                            Val::Int(LinExpr::var(self.solver.fresh_int()))
                        }
                    }
                    BinaryOp::Eq => match (l, r) {
                        (Val::Int(a), Val::Int(b)) => {
                            if let Some(proj) = self.eval_projected_state_eq(expr.origin_layer, lhs, rhs, &a, &b) {
                                Val::Bool(proj)
                            } else {
                                Val::Bool(BoolExpr::eq_lin(&a, &b))
                            }
                        }
                        (Val::Bool(a), Val::Bool(b)) => Val::Bool(BoolExpr::and(vec![
                            BoolExpr::implies(a.clone(), b.clone()),
                            BoolExpr::implies(b, a),
                        ])),
                        _ => unreachable!(),
                    },
                    BinaryOp::Neq => match (l, r) {
                        (Val::Int(a), Val::Int(b)) => {
                            if let Some(proj) = self.eval_projected_state_eq(expr.origin_layer, lhs, rhs, &a, &b) {
                                Val::Bool(BoolExpr::not(proj))
                            } else {
                                Val::Bool(BoolExpr::neq_lin(&a, &b))
                            }
                        }
                        (Val::Bool(a), Val::Bool(b)) => Val::Bool(BoolExpr::not(BoolExpr::and(vec![
                            BoolExpr::implies(a.clone(), b.clone()),
                            BoolExpr::implies(b, a),
                        ]))),
                        _ => unreachable!(),
                    },
                    BinaryOp::Lt => Val::Bool(BoolExpr::lt(&l.into_int(), &r.into_int())),
                    BinaryOp::Le => Val::Bool(BoolExpr::le(&l.into_int(), &r.into_int())),
                    BinaryOp::Gt => Val::Bool(BoolExpr::gt(&l.into_int(), &r.into_int())),
                    BinaryOp::Ge => Val::Bool(BoolExpr::ge(&l.into_int(), &r.into_int())),
                    BinaryOp::And => Val::Bool(BoolExpr::and(vec![l.into_bool(), r.into_bool()])),
                    BinaryOp::Or => Val::Bool(BoolExpr::or(vec![l.into_bool(), r.into_bool()])),
                    BinaryOp::Implies => Val::Bool(BoolExpr::implies(l.into_bool(), r.into_bool())),
                }
            }
            ExprKind::Quant {
                is_forall,
                var_name,
                res_idx,
                body,
                ..
            } => {
                let ridx = res_idx.expect("resolved res_idx");
                let exists_vars = self.pre[ridx].exists.clone();
                let mut items = Vec::with_capacity(exists_vars.len());
                for (i, alive) in exists_vars.into_iter().enumerate() {
                    let saved = env.vars.len();
                    env.push(var_name, Val::Int(LinExpr::constant(i as i64)));
                    let b = self.eval_expr(env, body).into_bool();
                    env.vars.truncate(saved);
                    if *is_forall {
                        items.push(BoolExpr::implies(alive, b));
                    } else {
                        items.push(BoolExpr::and(vec![alive, b]));
                    }
                }
                if *is_forall {
                    Val::Bool(BoolExpr::and(items))
                } else {
                    Val::Bool(BoolExpr::or(items))
                }
            }
        }
    }

    pub(super) fn verify_action(&mut self, action_idx: usize) {
        let act = &self.spec.actions[action_idx];

        // 1. Must declare `on Ok` and universal operational error states (`ResourceUnavailable`, `Timeout`).
        for (cat, desc) in [
            (ErrorCategory::Ok, "`on Ok` (accepted) outcome"),
            (ErrorCategory::ResourceUnavailable, "`on ResourceUnavailable` (universal error state)"),
            (ErrorCategory::Timeout, "`on Timeout` (universal error state)"),
        ] {
            if !act.branches.iter().any(|b| b.category == cat) {
                self.report(
                    "UNHANDLED_EDGE_CASE",
                    &act.name,
                    None,
                    act.loc,
                    &format!("Action '{}' does not handle {}.", act.name, desc),
                    Some(format!("{{\"missing\":{}}}", json_escape_str(cat.as_str()))),
                );
            }
        }

        // 1b. Conditionally universal error states based on action signature & flow.
        let has_res_param = act
            .params
            .iter()
            .any(|p| matches!(p.ty, ValueType::Resource { .. }));
        if has_res_param && !act.branches.iter().any(|b| b.category == ErrorCategory::NotFound) {
            self.report(
                "UNHANDLED_EDGE_CASE",
                &act.name,
                None,
                act.loc,
                &format!(
                    "Action '{}' takes resource parameter(s) but does not handle `on NotFound`.",
                    act.name
                ),
                Some("{\"missing\":\"NotFound\",\"reason\":\"action has resource parameter(s)\"}".to_string()),
            );
        }

        let uses_tx_locks = act.branches.iter().any(|b| Self::stmts_use_tx_locks(&b.body));
        if uses_tx_locks
            && !act
                .branches
                .iter()
                .any(|b| b.category == ErrorCategory::ConcurrencyConflict)
        {
            self.report(
                "UNHANDLED_EDGE_CASE",
                &act.name,
                None,
                act.loc,
                &format!(
                    "Action '{}' uses `tx locks(...)` but does not handle `on ConcurrencyConflict`.",
                    act.name
                ),
                Some("{\"missing\":\"ConcurrencyConflict\",\"reason\":\"action uses tx locks(...)\"}".to_string()),
            );
        }

        if let Some(ref ikey) = act.idempotency_key {
            if !act
                .branches
                .iter()
                .any(|b| b.category == ErrorCategory::DuplicateRequest)
            {
                self.report(
                    "UNHANDLED_EDGE_CASE",
                    &act.name,
                    None,
                    act.loc,
                    &format!(
                        "Action '{}' declares `idempotent by({})` but does not handle `on DuplicateRequest`.",
                        act.name, ikey
                    ),
                    Some(format!(
                        "{{\"missing\":\"DuplicateRequest\",\"idempotency_key\":{}}}",
                        json_escape_str(ikey)
                    )),
                );
            }
        }

        // 2. Every required infrastructure fault must be handled.
        for fname in &act.required_faults {
            if !act
                .branches
                .iter()
                .any(|b| b.category.fault_name() == Some(fname.as_str()))
            {
                self.report(
                    "UNHANDLED_EDGE_CASE",
                    &act.name,
                    None,
                    act.loc,
                    &format!("Declared fault '{}' is not handled by action '{}'.", fname, act.name),
                    Some(format!("{{\"fault\":{}}}", json_escape_str(fname))),
                );
            }
        }

        // 3. Permission completeness & satisfiability.
        let has_perms = self
            .spec
            .permissions
            .iter()
            .any(|p| p.action_idx == Some(action_idx));
        if has_perms {
            if !act
                .branches
                .iter()
                .any(|b| b.category == ErrorCategory::Unauthorized)
            {
                self.report(
                    "UNHANDLED_EDGE_CASE",
                    &act.name,
                    None,
                    act.loc,
                    "Action has permissions but does not handle `on Unauthorized`.",
                    Some("{\"missing\":\"Unauthorized\"}".to_string()),
                );
            }

            let perms: Vec<usize> = (0..self.spec.permissions.len())
                .filter(|&i| self.spec.permissions[i].action_idx == Some(action_idx))
                .collect();
            let perm_scope = Self::perm_needed_scope(self.spec, action_idx, self.opts.scope);
            let (any, each) = if perm_scope > self.opts.scope {
                let mut wide = self.with_permission_scope(perm_scope);
                let res = wide.check_action_permissions_satisfiable(action_idx, &perms);
                self.absorb_wide_flags(&wide);
                res
            } else {
                self.check_action_permissions_satisfiable(action_idx, &perms)
            };
            let act_name = self.spec.actions[action_idx].name.clone();
            let act_loc = self.spec.actions[action_idx].loc;
            match any {
                SatResult::Sat(_) => {
                    for (pi, res) in each {
                        match res {
                            SatResult::Sat(_) => {}
                            SatResult::Unsat => {
                                let perm_name = &self.spec.permissions[pi].name;
                                self.report(
                                    "DEAD_PERMISSION",
                                    &act_name,
                                    None,
                                    act_loc,
                                    &format!(
                                        "Permission '{}' of '{}' can never be satisfied under current rules (another permission still admits callers); it is dead.",
                                        perm_name, act_name
                                    ),
                                    Some(format!("{{\"permission\":{}}}", json_escape_str(perm_name))),
                                )
                            }
                            SatResult::Unknown => {
                                self.report_inconclusive(&act_name, None, act_loc, "permission satisfiability")
                            }
                        }
                    }
                }
                SatResult::Unsat => self.report(
                    "DEAD_PERMISSION",
                    &act_name,
                    None,
                    act_loc,
                    "No actor can ever satisfy the permissions for this action under current rules.",
                    None,
                ),
                SatResult::Unknown => {
                    self.report_inconclusive(&act_name, None, act_loc, "permission satisfiability")
                }
            }
        }

        // 4. Cross-system call authorization.
        if let Some(caller_sys_idx) = self.spec.actions[action_idx].system_idx {
            let caller_sys_name = self.spec.systems[caller_sys_idx].name.clone();
            let calls = self.spec.actions[action_idx].calls.clone();
            let act_name = self.spec.actions[action_idx].name.clone();
            let act_loc = self.spec.actions[action_idx].loc;
            for callee_name in calls {
                let Some(callee_idx) = self.spec.actions.iter().position(|a| a.name == callee_name) else {
                    continue;
                };
                let callee_has_perms = self
                    .spec
                    .permissions
                    .iter()
                    .any(|p| p.action_idx == Some(callee_idx));
                if !callee_has_perms {
                    continue;
                }
                let permitted = self.check_system_permitted_to_call(caller_sys_idx, callee_idx);
                if matches!(permitted, SatResult::Unknown) {
                    self.report_inconclusive(&act_name, None, act_loc, "system call authorization");
                } else if matches!(permitted, SatResult::Unsat) {
                    self.report(
                        "UNAUTHORIZED_SYSTEM_CALL",
                        &act_name,
                        None,
                        act_loc,
                        &format!(
                            "System '{}' calls '{}', but '{}' permissions never permit actor '{}'.",
                            caller_sys_name, callee_name, callee_name, caller_sys_name
                        ),
                        Some(format!(
                            "{{\"caller_system\":{},\"target_action\":{}}}",
                            json_escape_str(&caller_sys_name),
                            json_escape_str(&callee_name)
                        )),
                    );
                }
            }
        }
    }

    fn check_action_permissions_satisfiable(
        &mut self,
        action_idx: usize,
        perms: &[usize],
    ) -> (SatResult, Vec<(usize, SatResult)>) {
        self.solver.push();
        let actor_v = self.solver.fresh_int();
        Self::assert_domain(&mut self.solver, actor_v, self.actor_count);
        let any = self.check_action_permitted_for(action_idx, LinExpr::var(actor_v), None);
        let mut each = Vec::new();
        if matches!(any, SatResult::Sat(_)) && perms.len() > 1 {
            for &pi in perms {
                let res = self.check_action_permitted_for(action_idx, LinExpr::var(actor_v), Some(pi));
                each.push((pi, res));
            }
        }
        self.solver.pop();
        (any, each)
    }

    fn check_system_permitted_to_call(&mut self, caller_sys_idx: usize, callee_idx: usize) -> SatResult {
        let perm_scope = Self::perm_needed_scope(self.spec, callee_idx, self.opts.scope);
        if perm_scope > self.opts.scope {
            let mut wide = self.with_permission_scope(perm_scope);
            let caller_slot = (wide.opts.scope + caller_sys_idx) as i64;
            wide.solver.push();
            let res = wide.check_action_permitted_for(callee_idx, LinExpr::constant(caller_slot), None);
            wide.solver.pop();
            self.absorb_wide_flags(&wide);
            res
        } else {
            let caller_slot = (self.opts.scope + caller_sys_idx) as i64;
            self.solver.push();
            let res = self.check_action_permitted_for(callee_idx, LinExpr::constant(caller_slot), None);
            self.solver.pop();
            res
        }
    }

    /// Minimum bounded scope (clamped to `[base_scope, 16]`) needed so all resource parameters
    /// mentioned by `action_idx`'s permissions plus distinct `ref`-field projections in those
    /// permissions can denote distinct rows simultaneously without hitting pigeonhole bounds.
    pub(super) fn perm_needed_scope(spec: &Spec, action_idx: usize, base_scope: usize) -> usize {
        let act = &spec.actions[action_idx];
        let mut res_counts = vec![0usize; spec.resources.len()];
        let mut actor_slots = 1usize;
        for (k, p) in act.params.iter().enumerate() {
            let mentioned = spec
                .permissions
                .iter()
                .filter(|perm| perm.action_idx == Some(action_idx))
                .any(|perm| perm.param_names.get(k + 1).is_some_and(|name| Self::expr_mentions_ident(&perm.body, name)));
            if !mentioned {
                continue;
            }
            match p.ty {
                ValueType::Resource { res_idx: Some(r), .. } => res_counts[r] += 1,
                ValueType::Actor => actor_slots += 1,
                _ => {}
            }
        }
        let mut seen_res_projs: Vec<(usize, String)> = Vec::new();
        let mut seen_actor_projs: Vec<String> = Vec::new();
        for perm in spec.permissions.iter().filter(|p| p.action_idx == Some(action_idx)) {
            collect_perm_projections(
                spec,
                &perm.body,
                &perm.param_names[1..],
                &mut seen_res_projs,
                &mut seen_actor_projs,
            );
        }
        for (r, _) in seen_res_projs {
            res_counts[r] += 1;
        }
        actor_slots += seen_actor_projs.len();
        let mut needed = base_scope.max(actor_slots);
        for c in res_counts {
            needed = needed.max(c);
        }
        needed.clamp(base_scope, 16)
    }

    fn stmts_use_tx_locks(stmts: &[Stmt]) -> bool {
        let mut found = false;
        walk_stmts(stmts, &mut |st| {
            if matches!(&st.kind, StmtKind::Tx { locks, .. } if !locks.is_empty()) {
                found = true;
            }
        });
        found
    }

    pub(super) fn check_action_permitted_for(&mut self, action_idx: usize, actor_expr: LinExpr, only: Option<usize>) -> SatResult {
        let params = self.spec.actions[action_idx].params.clone();
        let relevant = self.params_mentioned_by_permissions(action_idx, params.len());
        let mut outcome = SatResult::Unsat;
        for rows in self.param_row_choices(&params, &relevant) {
            if self.out_of_time() {
                return SatResult::Unknown;
            }
            match self.check_action_permitted_with_rows(action_idx, only, &actor_expr, &params, rows.as_deref()) {
                SatResult::Sat(m) => return SatResult::Sat(m),
                SatResult::Unknown => outcome = SatResult::Unknown,
                SatResult::Unsat => {}
            }
        }
        outcome
    }

    pub(super) fn params_mentioned_by_permissions(&self, action_idx: usize, param_count: usize) -> Vec<bool> {
        (0..param_count)
            .map(|k| {
                self.spec.permissions.iter().filter(|p| p.action_idx == Some(action_idx)).any(|perm| {
                    perm.param_names.get(k + 1).is_some_and(|name| Self::expr_mentions_ident(&perm.body, name))
                })
            })
            .collect()
    }

    pub(super) fn param_row_choices(&self, params: &[ParamDecl], relevant: &[bool]) -> Vec<Option<Vec<usize>>> {
        match self.param_row_assignments(params, relevant) {
            Some(assignments) => assignments.into_iter().map(Some).collect(),
            None => vec![None],
        }
    }

    pub(super) fn param_row_value(&mut self, rows: Option<&[usize]>, k: usize) -> LinExpr {
        match rows {
            Some(rows) => LinExpr::constant(rows[k] as i64),
            None => match self.fresh_row() {
                Val::Int(row) => row,
                Val::Bool(_) => unreachable!("rows are integers"),
            },
        }
    }

    pub(super) fn at_row(&self, row: &LinExpr, mut holds: impl FnMut(usize) -> BoolExpr) -> BoolExpr {
        if row.terms.is_empty() {
            return holds(row.constant as usize);
        }
        BoolExpr::or(
            (0..self.opts.scope)
                .map(|slot| BoolExpr::and(vec![BoolExpr::eq_lin(row, &LinExpr::constant(slot as i64)), holds(slot)]))
                .collect(),
        )
    }

    pub(super) fn param_row_assignments(&self, params: &[ParamDecl], relevant: &[bool]) -> Option<Vec<Vec<usize>>> {
        let positions_by_type: Vec<Vec<usize>> = (0..self.spec.resources.len())
            .map(|ridx| {
                (0..params.len())
                    .filter(|&k| relevant[k])
                    .filter(|&k| matches!(params[k].ty, ValueType::Resource { res_idx: Some(ri), .. } if ri == ridx))
                    .collect()
            })
            .collect();
        let total = positions_by_type
            .iter()
            .fold(1usize, |acc, positions| acc.saturating_mul(row_aliasing_count(positions.len(), self.opts.scope)));
        if total > MAX_ROW_ASSIGNMENTS {
            return None;
        }

        let mut assignments = vec![vec![0usize; params.len()]];
        for positions in positions_by_type.iter().filter(|p| !p.is_empty()) {
            let aliasings = row_aliasings(positions.len(), self.opts.scope);
            let mut extended = Vec::with_capacity(assignments.len() * aliasings.len());
            for base in &assignments {
                for rows in &aliasings {
                    let mut next = base.clone();
                    for (i, &k) in positions.iter().enumerate() {
                        next[k] = rows[i];
                    }
                    extended.push(next);
                }
            }
            assignments = extended;
        }
        Some(assignments)
    }

    fn check_action_permitted_with_rows(
        &mut self,
        action_idx: usize,
        only: Option<usize>,
        actor_expr: &LinExpr,
        params: &[ParamDecl],
        rows: Option<&[usize]>,
    ) -> SatResult {
        self.solver.push();
        let mut param_vals = Vec::with_capacity(params.len());
        for (k, p) in params.iter().enumerate() {
            match p.ty {
                ValueType::Bool => param_vals.push(Val::Bool(BoolExpr::Var(self.solver.fresh_bool()))),
                ValueType::Actor => {
                    let v = self.solver.fresh_int();
                    Self::assert_domain(&mut self.solver, v, self.actor_count);
                    param_vals.push(Val::Int(LinExpr::var(v)));
                }
                ValueType::Resource { res_idx: Some(ridx), .. } => {
                    let row = self.param_row_value(rows, k);
                    let exists = self.at_row(&row, |slot| self.pre[ridx].exists[slot].clone());
                    self.solver.assert(exists);
                    param_vals.push(Val::Int(row));
                }
                _ => param_vals.push(Val::Int(LinExpr::var(self.solver.fresh_int()))),
            }
        }
        let mut perm_clauses = Vec::new();
        for (pi, perm) in self.spec.permissions.iter().enumerate() {
            if perm.action_idx != Some(action_idx) || only.is_some_and(|o| o != pi) {
                continue;
            }
            let mut env = Env::new();
            env.push(&perm.param_names[0], Val::Int(actor_expr.clone()));
            for (i, val) in param_vals.iter().enumerate() {
                env.push(&perm.param_names[i + 1], val.clone());
            }
            perm_clauses.push(self.eval_expr(&mut env, &perm.body).into_bool());
        }
        self.solver.assert(BoolExpr::or(perm_clauses));
        let result = self.solver.check_sat();
        self.solver.pop();
        result
    }

    /// Reports every distinct cycle in the action call graph rather than stopping at the first,
    /// so a cycle in a base layer cannot hide another cycle in a refined leaf layer.
    pub(super) fn verify_action_call_cycles(&mut self) {
        let n = self.spec.actions.len();
        if n == 0 {
            return;
        }
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (i, act) in self.spec.actions.iter().enumerate() {
            for callee in &act.calls {
                if let Some(j) = self.spec.actions.iter().position(|a| &a.name == callee) {
                    if !adj[i].contains(&j) {
                        adj[i].push(j);
                    }
                }
            }
        }
        for cycle in collect_all_cycles(&adj) {
            let names: Vec<&str> = cycle
                .iter()
                .map(|&idx| self.spec.actions[idx].name.as_str())
                .collect();
            let path = names.join(" -> ");
            let act = &self.spec.actions[cycle[0]];
            self.report(
                "ACTION_CALL_CYCLE",
                &act.name,
                None,
                act.loc,
                &format!("Cyclic cross-system action call detected: {}", path),
                Some(format!("{{\"cycle\":{}}}", json_escape_str(&path))),
            );
        }
    }

    pub(super) fn verify_event(&mut self, event_idx: usize) {
        let ev = &self.spec.events[event_idx];
        let Some((_, ridx)) = Self::event_primary_param(ev) else {
            return;
        };

        let res = &self.spec.resources[ridx];
        for (sidx, sname) in res.states.iter().enumerate() {
            let handled = ev.handlers.iter().any(|h| match h.state_idx {
                Some(handled_st) => {
                    handled_st == sidx
                        || (self.state_maps_to(res, sidx, handled_st)
                            && self.is_strict_descendant_layer(res.state_layer[sidx], ev.layer_idx))
                }
                None => false,
            });
            if handled {
                continue;
            }
            self.solver.push();
            let ex = self.pre[ridx].exists[0].clone();
            self.solver.assert(ex);
            let st_eq = BoolExpr::eq_lin(&self.pre[ridx].state[0], &LinExpr::constant(sidx as i64));
            self.solver.assert(st_eq);
            let reachability = self.solver.check_sat();
            if matches!(reachability, SatResult::Unknown) {
                self.report_inconclusive(&ev.name, None, ev.loc, "event state reachability");
            }
            if let SatResult::Sat(m) = reachability {
                let cx = format!(
                    "{{\"resource\":{},\"state\":{},\"example\":{}}}",
                    json_escape_str(&res.name),
                    json_escape_str(sname),
                    self.fmt_resource_snapshot_json(&m, ridx, 0)
                );
                self.report(
                    "UNHANDLED_EDGE_CASE",
                    &ev.name,
                    None,
                    ev.loc,
                    &format!(
                        "Event '{}' does not handle reachable state '{}.{}'.",
                        ev.name, res.name, sname
                    ),
                    Some(cx),
                );
            }
            self.solver.pop();
        }

        if let Some(caller_sys_idx) = ev.system_idx {
            let caller_sys_name = self.spec.systems[caller_sys_idx].name.clone();
            let ev_name = ev.name.clone();
            let ev_loc = ev.loc;
            let mut all_calls: Vec<String> = ev.calls.clone();
            for h in &ev.handlers {
                for c in &h.calls {
                    if !all_calls.contains(c) {
                        all_calls.push(c.clone());
                    }
                }
            }
            for callee_name in all_calls {
                let Some(callee_idx) = self.spec.actions.iter().position(|a| a.name == callee_name) else {
                    continue;
                };
                if !self.spec.permissions.iter().any(|p| p.action_idx == Some(callee_idx)) {
                    continue;
                }
                let permitted = self.check_system_permitted_to_call(caller_sys_idx, callee_idx);
                if matches!(permitted, SatResult::Unknown) {
                    self.report_inconclusive(&ev_name, None, ev_loc, "system call authorization");
                } else if matches!(permitted, SatResult::Unsat) {
                    self.report(
                        "UNAUTHORIZED_SYSTEM_CALL",
                        &ev_name,
                        None,
                        ev_loc,
                        &format!(
                            "Event '{}' (in system '{}') calls '{}', which does not permit actor '{}'.",
                            ev_name, caller_sys_name, callee_name, caller_sys_name
                        ),
                        Some(format!(
                            "{{\"caller_system\":{},\"target_action\":{}}}",
                            json_escape_str(&caller_sys_name),
                            json_escape_str(&callee_name)
                        )),
                    );
                }
            }
        }
    }

    /// Reports every distinct elementary cycle in the spawn/call graph that contains at least one
    /// `spawn`, deduplicating rotations of the same cycle so multi-spawn loops report once while
    /// distinct cycles across handlers, actions, or layers are all reported.
    pub(super) fn verify_event_spawn_cycles(&mut self) {
        let graph = self.spawn_call_graph();
        for cyc in collect_all_cycles(&graph.adj) {
            let ring = &cyc[..cyc.len() - 1];
            let Some(&(_, to)) = graph.spawn_edges.iter().find(|&&(from, to)| {
                (0..ring.len()).any(|i| ring[i] == from && ring[(i + 1) % ring.len()] == to)
            }) else {
                continue;
            };
            let start_pos = ring.iter().position(|&node| node == to).unwrap_or(0);
            let mut rotated = Vec::with_capacity(ring.len() + 1);
            rotated.extend_from_slice(&ring[start_pos..]);
            rotated.extend_from_slice(&ring[..start_pos]);
            rotated.push(rotated[0]);
            let names: Vec<&str> = rotated.iter().map(|&node| graph.node_names[node].as_str()).collect();
            let path = names.join(" -> ");
            let ev = &self.spec.events[rotated[0]];
            self.report(
                "EVENT_SPAWN_CYCLE",
                &ev.name,
                None,
                ev.loc,
                &format!("Cyclic event spawning detected: {}", path),
                Some(format!("{{\"cycle\":{}}}", json_escape_str(&path))),
            );
        }
    }

    fn spawn_call_graph(&self) -> SpawnCallGraph {
        let n_events = self.spec.events.len();
        let event_node = |name: &str| self.spec.events.iter().position(|e| e.name == name);
        let action_node = |name: &str| self.spec.actions.iter().position(|a| a.name == name).map(|i| n_events + i);
        let mut graph = SpawnCallGraph {
            adj: vec![Vec::new(); n_events + self.spec.actions.len()],
            spawn_edges: Vec::new(),
            node_names: self
                .spec
                .events
                .iter()
                .map(|e| e.name.clone())
                .chain(self.spec.actions.iter().map(|a| a.name.clone()))
                .collect(),
        };
        let mut add_edges = |from: usize, spawns: &[String], calls: &[String]| {
            for to in spawns.iter().filter_map(|name| event_node(name)) {
                if !graph.adj[from].contains(&to) {
                    graph.adj[from].push(to);
                }
                if !graph.spawn_edges.contains(&(from, to)) {
                    graph.spawn_edges.push((from, to));
                }
            }
            for to in calls.iter().filter_map(|name| action_node(name)) {
                if !graph.adj[from].contains(&to) {
                    graph.adj[from].push(to);
                }
            }
        };
        for (i, ev) in self.spec.events.iter().enumerate() {
            add_edges(i, &[], &ev.calls);
            for h in &ev.handlers {
                add_edges(i, &h.spawns, &h.calls);
            }
        }
        for (i, act) in self.spec.actions.iter().enumerate() {
            add_edges(n_events + i, &[], &act.calls);
            for br in &act.branches {
                add_edges(n_events + i, &br.spawns, &[]);
            }
        }
        graph
    }

    pub(super) fn fresh_actor(&mut self) -> LinExpr {
        let v = self.solver.fresh_int();
        Self::assert_domain(&mut self.solver, v, self.actor_count);
        LinExpr::var(v)
    }

    pub(super) fn fresh_row(&mut self) -> Val {
        let v = self.solver.fresh_int();
        Self::assert_domain(&mut self.solver, v, self.opts.scope);
        Val::Int(LinExpr::var(v))
    }

    pub(super) fn fresh_value_of(&mut self, ty: &ValueType) -> Val {
        match ty {
            ValueType::Bool => Val::Bool(BoolExpr::Var(self.solver.fresh_bool())),
            ValueType::Resource { .. } => self.fresh_row(),
            ValueType::Actor => Val::Int(self.fresh_actor()),
            _ => Val::Int(LinExpr::var(self.solver.fresh_int())),
        }
    }

    fn eval_model_lin_exact(m: &Model, lin: &LinExpr) -> I256 {
        let mut sum = I256::from_i128(i128::from(lin.constant));
        for &(v, c) in &lin.terms {
            let val = m.ints.get(v).copied().unwrap_or(0);
            sum = sum.add(I256::from_i128(i128::from(c) * i128::from(val)));
        }
        sum
    }

    /// Evaluates `lin` in exact 256-bit signed arithmetic and clamps to `i64` for counterexample
    /// display, avoiding order-dependent intermediate `i128` saturation.
    pub(super) fn eval_model_lin(m: &Model, lin: &LinExpr) -> i64 {
        Self::eval_model_lin_exact(m, lin).to_clamped_i64()
    }

    /// Evaluates `b` under `m`, returning `None` if any `LeZero(lin)` atom has `lin.overflowed`
    /// (whose terms were wiped by `LinExpr::overflow()`, so its value is indeterminate even under
    /// negation).
    pub(super) fn eval_model_bool_checked(m: &Model, b: &BoolExpr) -> Option<bool> {
        match b {
            BoolExpr::True => Some(true),
            BoolExpr::False => Some(false),
            BoolExpr::Var(v) => Some(m.bools.get(*v).copied().unwrap_or(false)),
            BoolExpr::LeZero(lin) => (!lin.overflowed).then(|| Self::eval_model_lin_exact(m, lin) <= I256::ZERO),
            BoolExpr::Not(inner) => Self::eval_model_bool_checked(m, inner).map(|v| !v),
            BoolExpr::And(items) => {
                let mut all = true;
                for item in items {
                    all &= Self::eval_model_bool_checked(m, item)?;
                }
                Some(all)
            }
            BoolExpr::Or(items) => {
                let mut any = false;
                for item in items {
                    any |= Self::eval_model_bool_checked(m, item)?;
                }
                Some(any)
            }
        }
    }

    pub(super) fn eval_model_bool(m: &Model, b: &BoolExpr) -> bool {
        Self::eval_model_bool_checked(m, b).unwrap_or(false)
    }

    fn fmt_resource_snapshot_json(&self, m: &Model, ridx: usize, slot: usize) -> String {
        let r = &self.spec.resources[ridx];
        let rv = &self.pre[ridx];
        let mut out = String::from("{");
        let mut first = true;
        if !r.states.is_empty() {
            let st_idx = Self::eval_model_lin(m, &rv.state[slot]) as usize;
            let st_name = r.states.get(st_idx).map(|s| s.as_str()).unwrap_or("?");
            out.push_str("\"state\":");
            out.push_str(&json_escape_str(st_name));
            first = false;
        }
        for (fidx, f) in r.fields.iter().enumerate() {
            if !first {
                out.push(',');
            }
            let val_str = match &rv.fields[fidx][slot] {
                Val::Int(lin) => Self::eval_model_lin(m, lin).to_string(),
                Val::Bool(b) => Self::eval_model_bool(m, b).to_string(),
            };
            out.push_str(&json_escape_str(&f.name));
            out.push(':');
            out.push_str(&json_escape_str(&val_str));
            first = false;
        }
        out.push('}');
        out
    }
}

struct SpawnCallGraph {
    adj: Vec<Vec<usize>>,
    spawn_edges: Vec<(usize, usize)>,
    node_names: Vec<String>,
}

fn perm_projection_path(e: &Expr, param_names: &[String]) -> Option<String> {
    match &e.kind {
        ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. } => {
            if let Some(k) = param_names.iter().position(|n| n == name) {
                Some(format!("$p{}", k))
            } else {
                Some(name.clone())
            }
        }
        ExprKind::Field { target, field, .. } => {
            perm_projection_path(target, param_names).map(|base| format!("{}.{}", base, field))
        }
        _ => None,
    }
}

fn collect_perm_projections(
    spec: &Spec,
    e: &Expr,
    param_names: &[String],
    seen_res: &mut Vec<(usize, String)>,
    seen_actor: &mut Vec<String>,
) {
    match &e.kind {
        ExprKind::Field { target, field_idx: Some(fidx), res_idx: Some(ridx), .. } => {
            if let Some(f) = spec.resources.get(*ridx).and_then(|r| r.fields.get(*fidx)) {
                let key = perm_projection_path(e, param_names)
                    .unwrap_or_else(|| format!("@{}:{}:{}", e.loc.file, e.loc.line, e.loc.col));
                match f.ty {
                    ValueType::Resource { res_idx: Some(target_ridx), .. } => {
                        let entry = (target_ridx, key);
                        if !seen_res.contains(&entry) {
                            seen_res.push(entry);
                        }
                    }
                    ValueType::Actor => {
                        if !seen_actor.contains(&key) {
                            seen_actor.push(key);
                        }
                    }
                    _ => {}
                }
            }
            collect_perm_projections(spec, target, param_names, seen_res, seen_actor);
        }
        ExprKind::Field { target, .. } => {
            collect_perm_projections(spec, target, param_names, seen_res, seen_actor);
        }
        ExprKind::Unary { operand, .. } => {
            collect_perm_projections(spec, operand, param_names, seen_res, seen_actor);
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_perm_projections(spec, lhs, param_names, seen_res, seen_actor);
            collect_perm_projections(spec, rhs, param_names, seen_res, seen_actor);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_perm_projections(spec, arg0, param_names, seen_res, seen_actor);
            collect_perm_projections(spec, arg1, param_names, seen_res, seen_actor);
        }
        ExprKind::InGroup { actor, .. } => {
            collect_perm_projections(spec, actor, param_names, seen_res, seen_actor);
        }
        ExprKind::Quant { res_idx: Some(r), var_name, body, .. } => {
            let key = format!("$q:{}:{}:{}:{}", e.loc.file, e.loc.line, e.loc.col, var_name);
            let entry = (*r, key);
            if !seen_res.contains(&entry) {
                seen_res.push(entry);
            }
            collect_perm_projections(spec, body, param_names, seen_res, seen_actor);
        }
        _ => {}
    }
}

fn row_aliasing_count(count: usize, scope: usize) -> usize {
    let mut partitions = vec![0usize; scope + 1];
    partitions[0] = 1;
    for _ in 0..count {
        for k in (1..=scope).rev() {
            partitions[k] = k.saturating_mul(partitions[k]).saturating_add(partitions[k - 1]);
        }
        partitions[0] = 0;
    }
    partitions.iter().fold(0usize, |acc, &n| acc.saturating_add(n))
}

fn row_aliasings(count: usize, scope: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut current = Vec::with_capacity(count);
    fn extend(count: usize, scope: usize, current: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if current.len() == count {
            out.push(current.clone());
            return;
        }
        let next_new_row = current.iter().max().map_or(0, |m| m + 1);
        for row in 0..=next_new_row.min(scope - 1) {
            current.push(row);
            extend(count, scope, current, out);
            current.pop();
        }
    }
    extend(count, scope, &mut current, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eval_model_bool_and_lin_are_exact_and_order_independent_at_i64_extremes() {
        let model = Model {
            bools: vec![],
            ints: vec![i64::MAX, i64::MAX, i64::MAX, i64::MAX],
        };
        // (MAX * x0) + (MAX * x1) - (MAX * x2) - (MAX * x3) + 1 == 1 > 0.
        // With `i128::saturating_add`, `(p0 + p1)` saturates to `i128::MAX`, making the sum
        // negative (`<= 0`) while re-ordered `(p0 - p2) + (p1 - p3) + 1` gives `+1`!
        let pos_first = LinExpr {
            terms: vec![(0, i64::MAX), (1, i64::MAX), (2, -i64::MAX), (3, -i64::MAX)],
            constant: 1,
            overflowed: false,
        };
        let alternating = LinExpr {
            terms: vec![(0, i64::MAX), (2, -i64::MAX), (1, i64::MAX), (3, -i64::MAX)],
            constant: 1,
            overflowed: false,
        };
        assert_eq!(Verifier::eval_model_lin(&model, &pos_first), 1);
        assert_eq!(Verifier::eval_model_lin(&model, &alternating), 1);
        assert!(!Verifier::eval_model_bool(&model, &BoolExpr::LeZero(pos_first)));
        assert!(!Verifier::eval_model_bool(&model, &BoolExpr::LeZero(alternating)));
    }
}
