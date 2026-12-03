use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, Model, SatResult, Solver};

#[derive(Debug, Clone, Copy)]
pub struct VerifyOptions {
    pub scope: usize,
    pub json_mode: bool,
}

#[derive(Debug, Clone)]
pub struct VerifyFinding {
    pub kind: String,
    pub subject: String,
    pub branch: Option<String>,
    pub rule: Option<String>,
    pub _line: usize,
    pub _col: usize,
    pub message: String,
    pub counterexample_json: Option<String>,
}

#[derive(Clone)]
struct ResVars {
    exists: Vec<BoolExpr>,
    state: Vec<LinExpr>,
    fields: Vec<Vec<Val>>,
}

#[derive(Clone)]
enum Val {
    Bool(BoolExpr),
    Int(LinExpr),
}

impl Val {
    fn into_bool(self) -> BoolExpr {
        match self {
            Val::Bool(b) => b,
            Val::Int(_) => unreachable!("expected bool value"),
        }
    }

    fn into_int(self) -> LinExpr {
        match self {
            Val::Int(l) => l,
            Val::Bool(_) => unreachable!("expected int value"),
        }
    }
}

struct Env {
    vars: Vec<(String, Val)>,
}

impl Env {
    fn new() -> Self {
        Self { vars: Vec::new() }
    }

    fn push(&mut self, name: &str, val: Val) {
        self.vars.push((name.to_string(), val));
    }

    fn lookup(&self, name: &str) -> Val {
        self.vars
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone())
            .expect("variable resolved by sema")
    }
}

struct Verifier<'a> {
    spec: &'a Spec,
    filename: &'a str,
    opts: VerifyOptions,
    actor_count: usize,
    solver: Solver,

    pre: Vec<ResVars>,
    actor_in_group: Vec<Vec<usize>>,
    rel_holds: Vec<Vec<Vec<usize>>>,

    finding_count: usize,
    json_first: bool,
    collect_only: bool,
    collected: Vec<VerifyFinding>,
}

pub fn verify_spec(filename: &str, spec: &Spec, mut opts: VerifyOptions) -> usize {
    opts.scope = opts.scope.clamp(2, 8);
    let mut v = Verifier::new(filename, spec, opts);
    v.run()
}

pub fn verify_spec_collect(filename: &str, spec: &Spec, mut opts: VerifyOptions) -> Vec<VerifyFinding> {
    opts.scope = opts.scope.clamp(2, 8);
    let mut v = Verifier::new(filename, spec, opts);
    v.collect_only = true;
    v.run();
    v.collected
}

impl<'a> Verifier<'a> {
    fn new(filename: &'a str, spec: &'a Spec, opts: VerifyOptions) -> Self {
        let mut solver = Solver::new();
        let scope = opts.scope;
        // Slots `0..scope` are generic actors; slots `scope..scope+systems.len()` are named systems.
        let actor_count = scope + spec.systems.len();

        let mut pre = Vec::with_capacity(spec.resources.len());
        for r in &spec.resources {
            pre.push(Self::alloc_res_vars(&mut solver, r, scope, actor_count));
        }

        let mut actor_in_group = Vec::with_capacity(spec.groups.len());
        for _ in 0..spec.groups.len() {
            let slots: Vec<usize> = (0..actor_count).map(|_| solver.fresh_bool()).collect();
            actor_in_group.push(slots);
        }

        // Assert group hierarchy transitive closure axioms for all actors (generic + systems).
        for a in 0..actor_count {
            for child in 0..spec.groups.len() {
                for anc in 0..spec.groups.len() {
                    if child != anc && spec.group_closure[child][anc] {
                        solver.assert(BoolExpr::implies(
                            BoolExpr::Var(actor_in_group[child][a]),
                            BoolExpr::Var(actor_in_group[anc][a]),
                        ));
                    }
                }
            }
        }

        // Pin exact group memberships for every declared `system` actor.
        for (sidx, sys) in spec.systems.iter().enumerate() {
            let slot = scope + sidx;
            for g in 0..spec.groups.len() {
                let is_member = sys
                    .group_idxs
                    .iter()
                    .any(|&direct_g| spec.group_closure[direct_g][g]);
                if is_member {
                    solver.assert(BoolExpr::Var(actor_in_group[g][slot]));
                } else {
                    solver.assert(BoolExpr::not(BoolExpr::Var(actor_in_group[g][slot])));
                }
            }
        }

        let mut rel_holds = Vec::with_capacity(spec.relations.len());
        for rel in &spec.relations {
            let l_cnt = if rel.left_type == ValueType::Actor { actor_count } else { scope };
            let r_cnt = if rel.right_type == ValueType::Actor { actor_count } else { scope };
            let mut mat = Vec::with_capacity(l_cnt);
            for _ in 0..l_cnt {
                let row = (0..r_cnt).map(|_| solver.fresh_bool()).collect();
                mat.push(row);
            }
            rel_holds.push(mat);
        }

        Self {
            spec,
            filename,
            opts,
            actor_count,
            solver,
            pre,
            actor_in_group,
            rel_holds,
            finding_count: 0,
            json_first: true,
            collect_only: false,
            collected: Vec::new(),
        }
    }

    fn alloc_res_vars(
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

    fn assert_domain(solver: &mut Solver, var: usize, count: usize) {
        let vx = LinExpr::var(var);
        solver.assert(BoolExpr::ge(&vx, &LinExpr::constant(0)));
        solver.assert(BoolExpr::le(&vx, &LinExpr::constant((count - 1) as i64)));
    }

    fn run(&mut self) -> usize {
        // Assert all global rules on state S.
        for i in 0..self.spec.rules.len() {
            let rule_expr = self.eval_rule(i);
            self.solver.assert(rule_expr);
        }

        if !self.collect_only && self.opts.json_mode {
            print!("{{\"file\":");
            json_escape_print(self.filename);
            println!(",\"scope\":{},\"findings\":[", self.opts.scope);
        }

        // Check 1: Rule satisfiability (a valid non-empty state exists).
        self.solver.push();
        for r in 0..self.spec.resources.len() {
            let ex = self.pre[r].exists[0].clone();
            self.solver.assert(ex);
        }
        match self.solver.check_sat() {
            SatResult::Sat(_) => {}
            SatResult::Unsat => self.report(
                "RULE_CONTRADICTION",
                "Rules",
                None,
                SrcLoc { line: 1, col: 1, file: 0 },
                "Global rules are mutually contradictory: no valid non-empty state exists.",
                None,
            ),
            SatResult::Unknown => {
                self.report_inconclusive("Rules", None, SrcLoc { line: 1, col: 1, file: 0 }, "rule satisfiability")
            }
        }
        self.solver.pop();

        // Check 2: Actions (required faults, Ok outcome, permission satisfiability, cross-system calls).
        for a in 0..self.spec.actions.len() {
            self.verify_action(a);
        }
        self.verify_action_call_cycles();

        // Check 3: Events (state exhaustiveness + event spawn cycle detection).
        for e in 0..self.spec.events.len() {
            self.verify_event(e);
        }
        self.verify_event_spawn_cycles();

        // Check 4: Idempotency & Race Conditions (tx boundaries, locks, SMT double-execution).
        self.verify_idempotency_and_races();

        // Check 5: Unbounded Inductive Invariant Preservation (∀N Skolemized QF_LIA proof).
        self.verify_inductive_invariants();

        // Check 6: Multi-Step Concurrent Interleavings (TOCTOU) & TLA+-style Liveness (~>).
        self.verify_interleavings_and_liveness();

        // Check 7: Column Indexing & Slow-Read Detection (B-tree leftmost-prefix matching).
        self.verify_indexes_and_reads();

        // Check 8: Production Reliability (lock-order deadlocks, dual-write outbox, dangling refs, callee faults).
        self.verify_reliability_checks();

        // Check 9: Operational Reliability (timeout budgets, retry amplification, N+1 loops).
        self.verify_operational_checks();

        // Check 10: Security, Saga Compensation, Dead Branches & PII Egress.
        self.verify_advanced_checks();

        if !self.collect_only {
            if self.opts.json_mode {
                println!("\n],\"finding_count\":{}}}", self.finding_count);
            } else if self.finding_count == 0 {
                println!(
                    "OK: {} verified cleanly (scope={}, rules={}, actions={}, events={})",
                    self.filename,
                    self.opts.scope,
                    self.spec.rules.len(),
                    self.spec.actions.len(),
                    self.spec.events.len()
                );
            } else {
                println!("FAILED: {} finding(s) in {}", self.finding_count, self.filename);
            }
        }

        self.finding_count
    }

    fn eval_rule(&mut self, rule_idx: usize) -> BoolExpr {
        let mut env = Env::new();
        let body = &self.spec.rules[rule_idx].body;
        self.eval_expr(&mut env, body).into_bool()
    }

    fn eval_projected_state_eq(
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

    fn is_strict_descendant_layer(&self, mut child: usize, ancestor: usize) -> bool {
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

    fn state_maps_to(&self, res: &ResourceDecl, mut st: usize, target: usize) -> bool {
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

    fn eval_expr(&mut self, env: &mut Env, expr: &Expr) -> Val {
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
                        for i in 0..scope {
                            let cond = BoolExpr::eq_lin(&tgt, &LinExpr::constant(i as i64));
                            let eq = BoolExpr::eq_lin(&LinExpr::var(out), &state_exprs[i]);
                            self.solver.assert(BoolExpr::implies(cond, eq));
                        }
                        Val::Int(LinExpr::var(out))
                    }
                    Some(fidx) => {
                        let fvals = rv.fields[*fidx].clone();
                        match fvals[0] {
                            Val::Int(_) => {
                                let out = self.solver.fresh_int();
                                for i in 0..scope {
                                    if let Val::Int(ref slot_e) = fvals[i] {
                                        let cond = BoolExpr::eq_lin(&tgt, &LinExpr::constant(i as i64));
                                        let eq = BoolExpr::eq_lin(&LinExpr::var(out), slot_e);
                                        self.solver.assert(BoolExpr::implies(cond, eq));
                                    }
                                }
                                Val::Int(LinExpr::var(out))
                            }
                            Val::Bool(_) => {
                                let out = self.solver.fresh_bool();
                                for i in 0..scope {
                                    if let Val::Bool(ref slot_b) = fvals[i] {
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
                    return Val::Bool(BoolExpr::Var(
                        self.rel_holds[ridx][a0.constant as usize][a1.constant as usize],
                    ));
                }
                let mut disj = Vec::new();
                for i in 0..scope {
                    for j in 0..scope {
                        disj.push(BoolExpr::and(vec![
                            BoolExpr::eq_lin(&a0, &LinExpr::constant(i as i64)),
                            BoolExpr::eq_lin(&a1, &LinExpr::constant(j as i64)),
                            BoolExpr::Var(self.rel_holds[ridx][i][j]),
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
                    return Val::Bool(BoolExpr::Var(
                        self.actor_in_group[gidx][a.constant as usize],
                    ));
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
                            panic!("non-linear multiplication not supported");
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
                let mut items = Vec::with_capacity(scope);
                for i in 0..scope {
                    let saved = env.vars.len();
                    env.push(var_name, Val::Int(LinExpr::constant(i as i64)));
                    let b = self.eval_expr(env, body).into_bool();
                    env.vars.truncate(saved);
                    let alive = exists_vars[i].clone();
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

    fn verify_action(&mut self, action_idx: usize) {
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

        // 1b. Conditionally universal error states based on action signature & flow:
        //     - `NotFound` when the action takes any resource parameter
        //     - `ConcurrencyConflict` when the action uses `tx ... locks(...)`
        //     - `DuplicateRequest` when the action uses `idempotent by(<key>)`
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

        // 3. If permissions exist for this action, verify:
        //    (a) `on Unauthorized` is declared, and
        //    (b) permissions are satisfiable under global rules (not dead/impossible).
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

            // Check that SOME actor (generic or system) can satisfy the permissions.
            self.solver.push();
            let actor_v = self.solver.fresh_int();
            Self::assert_domain(&mut self.solver, actor_v, self.actor_count);
            match self.check_action_permitted_for(action_idx, LinExpr::var(actor_v)) {
                SatResult::Sat(_) => {}
                SatResult::Unsat => self.report(
                    "DEAD_PERMISSION",
                    &act.name,
                    None,
                    act.loc,
                    "No actor can ever satisfy the permissions for this action under current rules.",
                    None,
                ),
                SatResult::Unknown => {
                    self.report_inconclusive(&act.name, None, act.loc, "permission satisfiability")
                }
            }
            self.solver.pop();
        }

        // 4. Cross-system call authorization: if this action belongs to a `system` and calls
        //    another action that has permissions, prove that `actor == CallerSystem` is permitted!
        if let Some(caller_sys_idx) = act.system_idx {
            let caller_sys_name = self.spec.systems[caller_sys_idx].name.clone();
            let caller_slot = (self.opts.scope + caller_sys_idx) as i64;
            let calls = act.calls.clone();
            let act_name = act.name.clone();
            let act_loc = act.loc;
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
                self.solver.push();
                let permitted = self.check_action_permitted_for(callee_idx, LinExpr::constant(caller_slot));
                self.solver.pop();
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

    fn check_action_permitted_for(&mut self, action_idx: usize, actor_expr: LinExpr) -> SatResult {
        let act = &self.spec.actions[action_idx];
        let mut param_vals = Vec::with_capacity(act.params.len());
        let mut res_seen = vec![0usize; self.spec.resources.len()];
        for p in &act.params {
            match p.ty {
                ValueType::Bool => param_vals.push(Val::Bool(BoolExpr::Var(self.solver.fresh_bool()))),
                ValueType::Actor => param_vals.push(Val::Int(LinExpr::constant(0))),
                ValueType::Resource { res_idx: Some(ridx), .. } => {
                    let slot = res_seen[ridx].min(self.opts.scope - 1);
                    res_seen[ridx] += 1;
                    let ex = self.pre[ridx].exists[slot].clone();
                    self.solver.assert(ex);
                    param_vals.push(Val::Int(LinExpr::constant(slot as i64)));
                }
                _ => param_vals.push(Val::Int(LinExpr::var(self.solver.fresh_int()))),
            }
        }
        let mut perm_clauses = Vec::new();
        for perm in &self.spec.permissions {
            if perm.action_idx != Some(action_idx) {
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
        self.solver.check_sat()
    }

    fn verify_action_call_cycles(&mut self) {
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
        let mut color = vec![0u8; n];
        let mut stack: Vec<usize> = Vec::new();
        for start in 0..n {
            if color[start] != 0 {
                continue;
            }
            if let Some(cycle) = dfs_cycle(start, &adj, &mut color, &mut stack) {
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
                break;
            }
        }
    }

    fn verify_event(&mut self, event_idx: usize) {
        let ev = &self.spec.events[event_idx];
        let Some(ridx) = ev.params.iter().find_map(|p| match p.ty {
            ValueType::Resource { res_idx: Some(r), .. } => Some(r),
            _ => None,
        }) else {
            return;
        };

        let res = &self.spec.resources[ridx];
        for (sidx, sname) in res.states.iter().enumerate() {
            let handled = ev.handlers.iter().any(|h| h.state_idx == Some(sidx));
            if handled {
                continue;
            }
            // Check via SMT if this state is actually reachable under the global rules!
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

        // Cross-system authorization for actions called by this event (if owned by a declared system).
        if let Some(caller_sys_idx) = ev.system_idx {
            let caller_sys_name = self.spec.systems[caller_sys_idx].name.clone();
            let caller_slot = (self.opts.scope + caller_sys_idx) as i64;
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
                self.solver.push();
                let permitted = self.check_action_permitted_for(callee_idx, LinExpr::constant(caller_slot));
                self.solver.pop();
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

    fn verify_event_spawn_cycles(&mut self) {
        let n = self.spec.events.len();
        if n == 0 {
            return;
        }
        // Build adjacency list from event index -> spawned event indices.
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (i, ev) in self.spec.events.iter().enumerate() {
            for h in &ev.handlers {
                for sp in &h.spawns {
                    if let Some(j) = self.spec.events.iter().position(|e| &e.name == sp) {
                        if !adj[i].contains(&j) {
                            adj[i].push(j);
                        }
                    }
                }
            }
        }

        // Standard 3-color DFS (0=unvisited, 1=visiting, 2=done) to detect spawn cycles.
        let mut color = vec![0u8; n];
        let mut stack: Vec<usize> = Vec::new();
        for start in 0..n {
            if color[start] != 0 {
                continue;
            }
            if let Some(cycle) = dfs_cycle(start, &adj, &mut color, &mut stack) {
                let names: Vec<&str> = cycle
                    .iter()
                    .map(|&idx| self.spec.events[idx].name.as_str())
                    .collect();
                let path = names.join(" -> ");
                let ev = &self.spec.events[cycle[0]];
                self.report(
                    "EVENT_SPAWN_CYCLE",
                    &ev.name,
                    None,
                    ev.loc,
                    &format!("Cyclic event spawning detected: {}", path),
                    Some(format!("{{\"cycle\":{}}}", json_escape_str(&path))),
                );
                break;
            }
        }
    }

    /* ---- Check 4: Idempotency & Race Condition Verification ---- */

    fn verify_idempotency_and_races(&mut self) {
        #[derive(Clone)]
        struct FlowWrite {
            flow_label: String,
            subject: String,
            branch: Option<String>,
            res_name: String,
            target_var: String,
            field_name: String,
            is_rmw: bool,
            locked: bool,
            distributed_lock: Option<String>,
            loc: SrcLoc,
        }

        let mut all_writes: Vec<FlowWrite> = Vec::new();

        // Analyze every action branch
        for aidx in 0..self.spec.actions.len() {
            let act = &self.spec.actions[aidx];
            let owner_sys = act.system_idx;
            let owner_sys_name = owner_sys
                .and_then(|i| self.spec.systems.get(i))
                .map(|s| s.name.clone())
                .unwrap_or_default();
            let act_name = act.name.clone();
            let is_idem = act.idempotent;
            let idem_key = act.idempotency_key.clone();
            let dist_lock = act.distributed_lock.clone();
            let params = act.params.clone();
            let branches = act.branches.clone();

            for br in &branches {
                if br.body.is_empty() {
                    continue;
                }
                let br_label = match &br.subcode {
                    Some(sc) => format!("on {}(\"{}\")", br.category.as_str(), sc),
                    None => format!("on {}", br.category.as_str()),
                };
                let flow_label = format!("{} :: {}", act_name, br_label);
                let mut local_writes = Vec::new();
                let mut local_res = Vec::new();
                self.scan_flow_stmts(
                    &act_name,
                    Some(&br_label),
                    &flow_label,
                    owner_sys,
                    &owner_sys_name,
                    &params,
                    &mut local_res,
                    &br.body,
                    None,
                    &[],
                    is_idem,
                    idem_key.as_deref(),
                    &mut local_writes,
                );
                for (res_name, target_var, field_name, is_rmw, locked, loc) in local_writes {
                    all_writes.push(FlowWrite {
                        flow_label: flow_label.clone(),
                        subject: act_name.clone(),
                        branch: Some(br_label.clone()),
                        res_name,
                        target_var,
                        field_name,
                        is_rmw,
                        locked,
                        distributed_lock: dist_lock.clone(),
                        loc,
                    });
                }
                if is_idem {
                    if let Some(ref k) = idem_key {
                        // Key-based idempotency: verify no split-tx hazard along any single execution path
                        let tx_seq = Self::max_sequential_txs(&br.body);
                        if tx_seq.len() > 1 {
                            self.report(
                                "SPLIT_TX_IDEMPOTENCY_HAZARD",
                                &act_name,
                                Some(&br_label),
                                br.loc,
                                &format!(
                                    "Action '{}' uses idempotency key '{}' but executes {} sequential transactions ({}) on one path. A crash between transactions can break key-based deduplication.",
                                    act_name,
                                    k,
                                    tx_seq.len(),
                                    tx_seq.join(" -> ")
                                ),
                                Some(format!(
                                    "{{\"idempotency_key\":{},\"sequential_txs\":[{}]}}",
                                    json_escape_str(k),
                                    tx_seq.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(",")
                                )),
                            );
                        }
                    } else {
                        // Natural idempotency (no key): prove f(f(x)) == f(x) via SMT
                        self.check_block_idempotency_smt(
                            &act_name,
                            &br_label,
                            &params,
                            &br.body,
                        );
                    }
                }
            }
        }

        // Analyze every event handler
        for eidx in 0..self.spec.events.len() {
            let ev = &self.spec.events[eidx];
            let owner_sys = ev.system_idx;
            let owner_sys_name = owner_sys
                .and_then(|i| self.spec.systems.get(i))
                .map(|s| s.name.clone())
                .unwrap_or_default();
            let ev_name = ev.name.clone();
            let is_idem = ev.idempotent;
            let idem_key = ev.idempotency_key.clone();
            let dist_lock = ev.distributed_lock.clone();
            let params = ev.params.clone();
            let handlers = ev.handlers.clone();
            let primary_var = params.first().map(|p| p._name.clone()).unwrap_or_default();

            for h in &handlers {
                if h.body.is_empty() {
                    continue;
                }
                let h_label = format!("on {}", h.state_name);
                let flow_label = format!("{} :: {}", ev_name, h_label);
                let mut local_writes = Vec::new();
                let mut local_res = Vec::new();
                self.scan_flow_stmts(
                    &ev_name,
                    Some(&h_label),
                    &flow_label,
                    owner_sys,
                    &owner_sys_name,
                    &params,
                    &mut local_res,
                    &h.body,
                    None,
                    &[],
                    is_idem,
                    idem_key.as_deref(),
                    &mut local_writes,
                );
                for (res_name, target_var, field_name, is_rmw, locked, loc) in local_writes {
                    all_writes.push(FlowWrite {
                        flow_label: flow_label.clone(),
                        subject: ev_name.clone(),
                        branch: Some(h_label.clone()),
                        res_name,
                        target_var,
                        field_name,
                        is_rmw,
                        locked,
                        distributed_lock: dist_lock.clone(),
                        loc,
                    });
                }
                if is_idem {
                    if let Some(ref k) = idem_key {
                        let tx_seq = Self::max_sequential_txs(&h.body);
                        if tx_seq.len() > 1 {
                            self.report(
                                "SPLIT_TX_IDEMPOTENCY_HAZARD",
                                &ev_name,
                                Some(&h_label),
                                h.loc,
                                &format!(
                                    "Event '{}' uses idempotency key '{}' but executes {} sequential transactions ({}) on one path. A crash between transactions can break key-based deduplication.",
                                    ev_name,
                                    k,
                                    tx_seq.len(),
                                    tx_seq.join(" -> ")
                                ),
                                Some(format!(
                                    "{{\"idempotency_key\":{},\"sequential_txs\":[{}]}}",
                                    json_escape_str(k),
                                    tx_seq.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(",")
                                )),
                            );
                        }
                    } else {
                        // If this event handler transitions the primary resource to another state whose handler is a no-op,
                        // then duplicate delivery of the same event hits the new state and does nothing -> provably idempotent!
                        let transitions_to_noop =
                            Self::find_state_transition(&h.body, &primary_var).is_some_and(|next_st| {
                                next_st != h.state_name
                                    && handlers.iter().any(|oh| {
                                        oh.state_name == next_st
                                            && oh.body.is_empty()
                                            && oh.calls.is_empty()
                                            && oh.spawns.is_empty()
                                    })
                            });
                        if !transitions_to_noop {
                            self.check_block_idempotency_smt(
                                &ev_name,
                                &h_label,
                                &params,
                                &h.body,
                            );
                        }
                    }
                }
            }
        }

        // Self-concurrent read-modify-write lost-update race check
        // (Skipped when the flow is `serialized` / `singleton` across pods, e.g. ShedLock!)
        for w in &all_writes {
            if w.is_rmw && !w.locked && w.distributed_lock.is_none() {
                self.report(
                    "CONCURRENT_WRITE_RACE",
                    &w.subject,
                    w.branch.as_deref(),
                    w.loc,
                    &format!(
                        "Read-modify-write on '{}.{}' ({}) is not serialized with `tx locks({})`. Two concurrent invocations can read the same value and cause a lost update.",
                        w.target_var, w.field_name, w.res_name, w.target_var
                    ),
                    Some(format!(
                        "{{\"resource\":{},\"field\":{},\"flow\":{},\"interleaving\":[\"T1 reads {}.{}\",\"T2 reads {}.{}\",\"T1 writes {}.{}\",\"T2 overwrites {}.{} (lost update)\"]}}",
                        json_escape_str(&w.res_name),
                        json_escape_str(&w.field_name),
                        json_escape_str(&w.flow_label),
                        w.target_var, w.field_name,
                        w.target_var, w.field_name,
                        w.target_var, w.field_name,
                        w.target_var, w.field_name
                    )),
                );
            }
        }

        // Cross-flow concurrent write-write race check on same (Resource, field)
        let mut reported_pairs: Vec<(String, String, String, String)> = Vec::new();
        for i in 0..all_writes.len() {
            for j in (i + 1)..all_writes.len() {
                let a = &all_writes[i];
                let b = &all_writes[j];
                if a.flow_label == b.flow_label {
                    continue;
                }
                // Mutually exclusive if both flows hold the same named distributed lock (e.g. ShedLock)
                if a.distributed_lock.is_some() && a.distributed_lock == b.distributed_lock {
                    continue;
                }
                if a.res_name == b.res_name && a.field_name == b.field_name && (!a.locked || !b.locked) {
                    let key = (
                        a.flow_label.clone(),
                        b.flow_label.clone(),
                        a.res_name.clone(),
                        a.field_name.clone(),
                    );
                    if reported_pairs.contains(&key) {
                        continue;
                    }
                    reported_pairs.push(key);
                    self.report(
                        "CONCURRENT_WRITE_RACE",
                        &a.subject,
                        a.branch.as_deref(),
                        a.loc,
                        &format!(
                            "Concurrent write race on '{}.{}' between '{}' and '{}' without mutually locking `tx locks(...)` on both flows.",
                            a.res_name, a.field_name, a.flow_label, b.flow_label
                        ),
                        Some(format!(
                            "{{\"resource\":{},\"field\":{},\"flow_a\":{},\"flow_b\":{},\"flow_a_locked\":{},\"flow_b_locked\":{}}}",
                            json_escape_str(&a.res_name),
                            json_escape_str(&a.field_name),
                            json_escape_str(&a.flow_label),
                            json_escape_str(&b.flow_label),
                            a.locked,
                            b.locked
                        )),
                    );
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_flow_stmts(
        &mut self,
        subject: &str,
        branch: Option<&str>,
        flow_label: &str,
        owner_sys: Option<usize>,
        owner_sys_name: &str,
        params: &[ParamDecl],
        local_res: &mut Vec<(String, String)>,
        stmts: &[Stmt],
        active_tx: Option<&str>,
        active_locks: &[String],
        is_idem: bool,
        caller_idem_key: Option<&str>,
        writes_out: &mut Vec<(String, String, String, bool, bool, SrcLoc)>,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Tx { label, locks, body } => {
                    let tx_name = label.as_deref().unwrap_or("tx");
                    let mut next_locks = active_locks.to_vec();
                    for l in locks {
                        if !next_locks.contains(l) {
                            next_locks.push(l.clone());
                        }
                    }
                    self.scan_flow_stmts(
                        subject,
                        branch,
                        flow_label,
                        owner_sys,
                        owner_sys_name,
                        params,
                        local_res,
                        body,
                        Some(tx_name),
                        &next_locks,
                        is_idem,
                        caller_idem_key,
                        writes_out,
                    );
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.scan_flow_stmts(
                        subject, branch, flow_label, owner_sys, owner_sys_name, params, local_res,
                        then_body, active_tx, active_locks, is_idem, caller_idem_key, writes_out,
                    );
                    self.scan_flow_stmts(
                        subject, branch, flow_label, owner_sys, owner_sys_name, params, local_res,
                        else_body, active_tx, active_locks, is_idem, caller_idem_key, writes_out,
                    );
                }
                StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                    if let Some(target_act) = self.spec.actions.iter().find(|a| a.name == *callee) {
                        let target_sys = target_act.system_idx;
                        let target_sys_name = target_sys
                            .and_then(|i| self.spec.systems.get(i))
                            .map(|s| s.name.clone())
                            .unwrap_or_default();
                        let target_is_idem = target_act.idempotent;
                        let target_idem_key = target_act.idempotency_key.clone();
                        let target_key_idx = target_idem_key
                            .as_ref()
                            .and_then(|k| target_act.params.iter().position(|p| &p._name == k));
                        let target_has_effects = target_act.branches.iter().any(|b| !b.body.is_empty());

                        if let Some(tx_name) = active_tx {
                            if owner_sys.is_some() && target_sys.is_some() && owner_sys != target_sys {
                                self.report(
                                    "CROSS_SYSTEM_TX",
                                    subject,
                                    branch,
                                    st.loc,
                                    &format!(
                                        "Cross-system call '{}' ({}) inside transaction '{}' of '{}'. Move remote calls outside `tx` or use an outbox `spawn`.",
                                        callee, target_sys_name, tx_name, owner_sys_name
                                    ),
                                    Some(format!(
                                        "{{\"tx\":{},\"caller_system\":{},\"callee\":{},\"callee_system\":{}}}",
                                        json_escape_str(tx_name),
                                        json_escape_str(owner_sys_name),
                                        json_escape_str(callee),
                                        json_escape_str(&target_sys_name)
                                    )),
                                );
                            }
                        }
                        if is_idem && !target_is_idem && target_has_effects {
                            self.report(
                                "NON_IDEMPOTENT_DEPENDENCY",
                                subject,
                                branch,
                                st.loc,
                                &format!(
                                    "Idempotent '{}' calls non-idempotent action '{}'. Mark '{}' as `idempotent` or isolate side effects.",
                                    subject, callee, callee
                                ),
                                Some(format!(
                                    "{{\"caller\":{},\"callee\":{}}}",
                                    json_escape_str(subject),
                                    json_escape_str(callee)
                                )),
                            );
                        }
                        // Check idempotency key propagation into downstream keyed action
                        if let (Some(ckey), Some(tkey), Some(tidx)) =
                            (caller_idem_key, target_idem_key.as_deref(), target_key_idx)
                        {
                            if !args.is_empty() {
                                let propagated = args.get(tidx).is_some_and(|a| Self::expr_mentions_ident(a, ckey));
                                if !propagated {
                                    self.report(
                                        "MISSING_IDEMPOTENCY_KEY_PROPAGATION",
                                        subject,
                                        branch,
                                        st.loc,
                                        &format!(
                                            "Call to keyed idempotent action '{}' does not propagate caller idempotency key '{}' into parameter '{}'.",
                                            callee, ckey, tkey
                                        ),
                                        Some(format!(
                                            "{{\"caller\":{},\"caller_key\":{},\"callee\":{},\"callee_key_param\":{}}}",
                                            json_escape_str(subject),
                                            json_escape_str(ckey),
                                            json_escape_str(callee),
                                            json_escape_str(tkey)
                                        )),
                                    );
                                }
                            }
                        }
                    }
                }
                StmtKind::Spawn { event_name, args, .. } => {
                    if let Some(ev) = self.spec.events.iter().find(|e| e.name == *event_name) {
                        let ev_has_effects = ev.handlers.iter().any(|h| !h.body.is_empty());
                        let ev_is_idem = ev.idempotent;
                        let ev_idem_key = ev.idempotency_key.clone();
                        let ev_key_idx = ev_idem_key
                            .as_ref()
                            .and_then(|k| ev.params.iter().position(|p| &p._name == k));
                        if is_idem && !ev_is_idem && ev_has_effects {
                            self.report(
                                "NON_IDEMPOTENT_DEPENDENCY",
                                subject,
                                branch,
                                st.loc,
                                &format!(
                                    "Idempotent '{}' spawns non-idempotent event '{}'. Duplicate execution may trigger duplicate downstream effects.",
                                    subject, event_name
                                ),
                                Some(format!(
                                    "{{\"caller\":{},\"spawned_event\":{}}}",
                                    json_escape_str(subject),
                                    json_escape_str(event_name)
                                )),
                            );
                        }
                        if let (Some(ckey), Some(ekey), Some(eidx)) =
                            (caller_idem_key, ev_idem_key.as_deref(), ev_key_idx)
                        {
                            if !args.is_empty() {
                                let propagated = args.get(eidx).is_some_and(|a| Self::expr_mentions_ident(a, ckey));
                                if !propagated {
                                    self.report(
                                        "MISSING_IDEMPOTENCY_KEY_PROPAGATION",
                                        subject,
                                        branch,
                                        st.loc,
                                        &format!(
                                            "Spawn of keyed idempotent event '{}' does not propagate caller idempotency key '{}' into parameter '{}'.",
                                            event_name, ckey, ekey
                                        ),
                                        Some(format!(
                                            "{{\"caller\":{},\"caller_key\":{},\"spawned_event\":{},\"event_key_param\":{}}}",
                                            json_escape_str(subject),
                                            json_escape_str(ckey),
                                            json_escape_str(event_name),
                                            json_escape_str(ekey)
                                        )),
                                    );
                                }
                            }
                        }
                    }
                }
                StmtKind::Assign {
                    target_name,
                    field_name,
                    value,
                } => {
                    let res_name = local_res
                        .iter()
                        .rev()
                        .find(|(v, _)| v == target_name)
                        .map(|(_, r)| r.clone())
                        .or_else(|| {
                            params
                                .iter()
                                .find(|p| p._name == *target_name)
                                .and_then(|p| match &p.ty {
                                    ValueType::Resource { name, .. } => Some(name.clone()),
                                    _ => None,
                                })
                        })
                        .unwrap_or_else(|| target_name.clone());
                    let is_rmw = Self::expr_reads_field(value, target_name, field_name);
                    let in_tx = active_tx.is_some();
                    let locked = in_tx && active_locks.iter().any(|l| l == target_name || l == &res_name);
                    if !in_tx {
                        self.report(
                            "UNPROTECTED_MUTATION",
                            subject,
                            branch,
                            st.loc,
                            &format!(
                                "Mutation '{}.{}' in '{}' occurs outside any `tx {{ ... }}` transactional boundary.",
                                target_name, field_name, flow_label
                            ),
                            Some(format!(
                                "{{\"resource\":{},\"target\":{},\"field\":{}}}",
                                json_escape_str(&res_name),
                                json_escape_str(target_name),
                                json_escape_str(field_name)
                            )),
                        );
                    }
                    writes_out.push((
                        res_name,
                        target_name.clone(),
                        field_name.clone(),
                        is_rmw,
                        locked,
                        st.loc,
                    ));
                }
                StmtKind::Create { var_name, res_name, .. } => {
                    if let Some(v) = var_name {
                        local_res.push((v.clone(), res_name.clone()));
                    }
                    let in_tx = active_tx.is_some();
                    if !in_tx {
                        self.report(
                            "UNPROTECTED_MUTATION",
                            subject,
                            branch,
                            st.loc,
                            &format!(
                                "Creating '{}' in '{}' occurs outside any `tx {{ ... }}` transactional boundary.",
                                res_name, flow_label
                            ),
                            Some(format!(
                                "{{\"op\":\"create\",\"resource\":{}}}",
                                json_escape_str(res_name)
                            )),
                        );
                    }
                    if is_idem && caller_idem_key.is_none() {
                        self.report(
                            "NON_IDEMPOTENT_MUTATION",
                            subject,
                            branch,
                            st.loc,
                            &format!(
                                "Declared `idempotent` without an idempotency key, but `create {}` allocates a duplicate resource on retry. Use `upsert {}` or `idempotent by(<key>)`.",
                                res_name, res_name
                            ),
                            Some(format!(
                                "{{\"op\":\"create\",\"resource\":{},\"issue\":\"duplicate resource on retry\"}}",
                                json_escape_str(res_name)
                            )),
                        );
                    }
                }
                StmtKind::Upsert { var_name, res_name, .. } => {
                    if let Some(v) = var_name {
                        local_res.push((v.clone(), res_name.clone()));
                    }
                    if active_tx.is_none() {
                        self.report(
                            "UNPROTECTED_MUTATION",
                            subject,
                            branch,
                            st.loc,
                            &format!(
                                "Upserting '{}' in '{}' occurs outside any `tx {{ ... }}` transactional boundary.",
                                res_name, flow_label
                            ),
                            Some(format!(
                                "{{\"op\":\"upsert\",\"resource\":{}}}",
                                json_escape_str(res_name)
                            )),
                        );
                    }
                }
                StmtKind::Delete { target_name, by_key } => {
                    let res_name = if by_key.is_some() {
                        target_name.clone()
                    } else {
                        local_res
                            .iter()
                            .rev()
                            .find(|(v, _)| v == target_name)
                            .map(|(_, r)| r.clone())
                            .or_else(|| {
                                params
                                    .iter()
                                    .find(|p| p._name == *target_name)
                                    .and_then(|p| match &p.ty {
                                        ValueType::Resource { name, .. } => Some(name.clone()),
                                        _ => None,
                                    })
                            })
                            .unwrap_or_else(|| target_name.clone())
                    };
                    let in_tx = active_tx.is_some();
                    let locked = in_tx && active_locks.iter().any(|l| l == target_name || l == &res_name);
                    if !in_tx {
                        self.report(
                            "UNPROTECTED_MUTATION",
                            subject,
                            branch,
                            st.loc,
                            &format!(
                                "Deleting '{}' ({}) in '{}' occurs outside any `tx {{ ... }}` transactional boundary.",
                                target_name, res_name, flow_label
                            ),
                            Some(format!(
                                "{{\"op\":\"delete\",\"resource\":{},\"target\":{}}}",
                                json_escape_str(&res_name),
                                json_escape_str(target_name)
                            )),
                        );
                    }
                    writes_out.push((
                        res_name,
                        target_name.clone(),
                        "state".to_string(),
                        false,
                        locked,
                        st.loc,
                    ));
                }
                StmtKind::Query { var_name, res_name, .. } => {
                    if let Some(v) = var_name {
                        local_res.push((v.clone(), res_name.clone()));
                    }
                }
                StmtKind::ForQuery {
                    var_name,
                    res_name,
                    body,
                    ..
                } => {
                    let saved = local_res.len();
                    local_res.push((var_name.clone(), res_name.clone()));
                    self.scan_flow_stmts(
                        subject, branch, flow_label, owner_sys, owner_sys_name, params, local_res,
                        body, active_tx, active_locks, is_idem, caller_idem_key, writes_out,
                    );
                    local_res.truncate(saved);
                }
                StmtKind::Assume { .. } | StmtKind::Return { .. } => {}
            }
        }
    }

    fn stmts_use_tx_locks(stmts: &[Stmt]) -> bool {
        for st in stmts {
            match &st.kind {
                StmtKind::Tx { locks, body, .. } => {
                    if !locks.is_empty() || Self::stmts_use_tx_locks(body) {
                        return true;
                    }
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    if Self::stmts_use_tx_locks(then_body) || Self::stmts_use_tx_locks(else_body) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn expr_mentions_ident(e: &Expr, target: &str) -> bool {
        match &e.kind {
            ExprKind::Ident { name, .. } => name == target,
            ExprKind::Field { target: t, .. } => Self::expr_mentions_ident(t, target),
            ExprKind::Unary { operand, .. } => Self::expr_mentions_ident(operand, target),
            ExprKind::Binary { lhs, rhs, .. } => {
                Self::expr_mentions_ident(lhs, target) || Self::expr_mentions_ident(rhs, target)
            }
            ExprKind::RelCall { arg0, arg1, .. } => {
                Self::expr_mentions_ident(arg0, target) || Self::expr_mentions_ident(arg1, target)
            }
            _ => false,
        }
    }

    fn max_sequential_txs(stmts: &[Stmt]) -> Vec<String> {
        let mut seq = Vec::new();
        for st in stmts {
            match &st.kind {
                StmtKind::Tx { label, .. } => {
                    seq.push(label.clone().unwrap_or_else(|| "tx".to_string()));
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    let t = Self::max_sequential_txs(then_body);
                    let e = Self::max_sequential_txs(else_body);
                    if t.len() >= e.len() {
                        seq.extend(t);
                    } else {
                        seq.extend(e);
                    }
                }
                _ => {}
            }
        }
        seq
    }

    fn expr_reads_field(e: &Expr, target: &str, field: &str) -> bool {
        match &e.kind {
            ExprKind::Field { target: t, field: f, .. } => {
                if f == field {
                    if let ExprKind::Ident { name, .. } = &t.kind {
                        if name == target {
                            return true;
                        }
                    }
                }
                Self::expr_reads_field(t, target, field)
            }
            ExprKind::Unary { operand, .. } => Self::expr_reads_field(operand, target, field),
            ExprKind::Binary { lhs, rhs, .. } => {
                Self::expr_reads_field(lhs, target, field) || Self::expr_reads_field(rhs, target, field)
            }
            ExprKind::RelCall { arg0, arg1, .. } => {
                Self::expr_reads_field(arg0, target, field) || Self::expr_reads_field(arg1, target, field)
            }
            ExprKind::InGroup { actor, .. } => Self::expr_reads_field(actor, target, field),
            ExprKind::Quant { body, .. } => Self::expr_reads_field(body, target, field),
            _ => false,
        }
    }

    fn find_state_transition(stmts: &[Stmt], primary_var: &str) -> Option<String> {
        for st in stmts {
            match &st.kind {
                StmtKind::Assign {
                    target_name,
                    field_name,
                    value,
                } if target_name == primary_var && field_name == "state" => {
                    if let ExprKind::Ident { name, .. } = &value.kind {
                        return Some(name.clone());
                    }
                }
                StmtKind::Tx { body, .. } => {
                    if let Some(s) = Self::find_state_transition(body, primary_var) {
                        return Some(s);
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// Uses the QF_LIA SMT solver to check whether applying a branch's integer field assignments
    /// twice produces a different state than applying them once (`f(f(x)) != f(x)`).
    fn check_block_idempotency_smt(
        &mut self,
        subject: &str,
        branch: &str,
        params: &[ParamDecl],
        stmts: &[Stmt],
    ) {
        let mut assigns: Vec<(&str, &str, &Expr, SrcLoc)> = Vec::new();
        Self::collect_int_assigns(stmts, &mut assigns);
        for (target_name, field_name, rhs, loc) in assigns {
            let mut s = Solver::new();
            let x0_v = s.fresh_int();
            let x0 = LinExpr::var(x0_v);
            let mut pvars: Vec<(String, usize)> = Vec::new();
            for p in params {
                if p.ty == ValueType::Int {
                    let pv = s.fresh_int();
                    pvars.push((p._name.clone(), pv));
                }
            }
            let Some(x1) = Self::eval_lin_for_idem(rhs, target_name, field_name, &x0, &pvars) else {
                continue;
            };
            let Some(x2) = Self::eval_lin_for_idem(rhs, target_name, field_name, &x1, &pvars) else {
                continue;
            };
            // Check if there exists an input where running twice differs from running once (x2 != x1)
            s.assert(BoolExpr::not(BoolExpr::eq_lin(&x2, &x1)));
            let duplicate_run = s.check_sat();
            if matches!(duplicate_run, SatResult::Unknown) {
                self.report_inconclusive(subject, Some(branch), loc, "idempotency");
            }
            if let SatResult::Sat(m) = duplicate_run {
                let v0 = Self::eval_model_lin(&m, &x0);
                let v1 = Self::eval_model_lin(&m, &x1);
                let v2 = Self::eval_model_lin(&m, &x2);
                self.report(
                    "NON_IDEMPOTENT_MUTATION",
                    subject,
                    Some(branch),
                    loc,
                    &format!(
                        "Declared `idempotent`, but mutating '{}.{}' changes state on duplicate execution (f(f(x)) != f(x)).",
                        target_name, field_name
                    ),
                    Some(format!(
                        "{{\"target\":\"{}.{}\",\"initial\":{},\"after_1st_run\":{},\"after_2nd_run\":{}}}",
                        target_name, field_name, v0, v1, v2
                    )),
                );
            }
        }
    }

    fn collect_int_assigns<'b>(stmts: &'b [Stmt], out: &mut Vec<(&'b str, &'b str, &'b Expr, SrcLoc)>) {
        for st in stmts {
            match &st.kind {
                StmtKind::Assign {
                    target_name,
                    field_name,
                    value,
                } if value.ty == ValueType::Int => {
                    out.push((target_name.as_str(), field_name.as_str(), value, st.loc));
                }
                StmtKind::Tx { body, .. } => Self::collect_int_assigns(body, out),
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    Self::collect_int_assigns(then_body, out);
                    Self::collect_int_assigns(else_body, out);
                }
                _ => {}
            }
        }
    }

    fn eval_lin_for_idem(
        e: &Expr,
        target: &str,
        field: &str,
        cur_val: &LinExpr,
        pvars: &[(String, usize)],
    ) -> Option<LinExpr> {
        match &e.kind {
            ExprKind::IntLit(n) => Some(LinExpr::constant(*n)),
            ExprKind::Ident { name, .. } => {
                pvars.iter().find(|(n, _)| n == name).map(|(_, v)| LinExpr::var(*v))
            }
            ExprKind::Field {
                target: t,
                field: f,
                ..
            } => {
                if f == field {
                    if let ExprKind::Ident { name, .. } = &t.kind {
                        if name == target {
                            return Some(cur_val.clone());
                        }
                    }
                }
                None
            }
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => Self::eval_lin_for_idem(operand, target, field, cur_val, pvars).map(|l| l.scale(-1)),
            ExprKind::Binary { op, lhs, rhs } => {
                let l = Self::eval_lin_for_idem(lhs, target, field, cur_val, pvars)?;
                let r = Self::eval_lin_for_idem(rhs, target, field, cur_val, pvars)?;
                match op {
                    BinaryOp::Add => Some(l.add(&r)),
                    BinaryOp::Sub => Some(l.sub(&r)),
                    BinaryOp::Mul => {
                        if l.terms.is_empty() {
                            Some(r.scale_by_constant(&l))
                        } else if r.terms.is_empty() {
                            Some(l.scale_by_constant(&r))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /* ---- Check 5: Unbounded Inductive Invariant Prover (∀N objects, Skolemized QF_LIA) ---- */

    fn verify_inductive_invariants(&mut self) {
        // Extract single-resource universally quantified rules: `forall v: R => body(v)`
        let mut single_res_rules: Vec<(usize, String, String, usize, Expr)> = Vec::new();
        for (ri, rule) in self.spec.rules.iter().enumerate() {
            if let ExprKind::Quant {
                is_forall: true,
                var_name,
                res_idx: Some(ridx),
                body,
                ..
            } = &rule.body.kind
            {
                if Self::is_pure_single_res_expr(body, var_name) {
                    single_res_rules.push((
                        ri,
                        rule.name.clone(),
                        var_name.clone(),
                        *ridx,
                        (**body).clone(),
                    ));
                }
            }
        }
        if single_res_rules.is_empty() {
            return;
        }

        // Collect all (subject, branch_label, params, init_state_eq, body) to check
        let mut flows: Vec<(String, String, Vec<ParamDecl>, Option<(String, usize)>, Vec<Stmt>)> =
            Vec::new();
        for act in &self.spec.actions {
            for br in &act.branches {
                if br.body.is_empty() {
                    continue;
                }
                let bl = match &br.subcode {
                    Some(sc) => format!("on {}(\"{}\")", br.category.as_str(), sc),
                    None => format!("on {}", br.category.as_str()),
                };
                flows.push((act.name.clone(), bl, act.params.clone(), None, br.body.clone()));
            }
        }
        for ev in &self.spec.events {
            let primary_var = ev.params.first().map(|p| p._name.clone()).unwrap_or_default();
            for h in &ev.handlers {
                if h.body.is_empty() {
                    continue;
                }
                let init_st = h.state_idx.map(|sidx| (primary_var.clone(), sidx));
                flows.push((
                    ev.name.clone(),
                    format!("on {}", h.state_name),
                    ev.params.clone(),
                    init_st,
                    h.body.clone(),
                ));
            }
        }

        for (subject, branch_label, params, init_st, stmts) in flows {
            // Enumerate all symbolic execution paths through `if`/`else`,
            // tracking both parameter resources and locally bound (`query`/`create`/`upsert`/`for`) resources!
            let mut init_res_vars: Vec<(String, usize)> = Vec::new();
            for p in &params {
                if let ValueType::Resource {
                    res_idx: Some(ridx),
                    ..
                } = p.ty
                {
                    init_res_vars.push((p._name.clone(), ridx));
                }
            }
            let mut paths: Vec<(
                Vec<(Expr, bool)>,
                Vec<(String, String, Expr, SrcLoc)>,
                Vec<(String, usize)>,
            )> = Vec::new();
            self.collect_exec_paths(&stmts, Vec::new(), Vec::new(), init_res_vars, &mut paths);

            for (path_conds, assigns, res_vars) in paths {
                if assigns.is_empty() {
                    continue;
                }
                // Group assignments by mutated resource variable (params OR locally queried/created/upserted rows!)
                let mut mutated_params: Vec<(String, usize)> = Vec::new();
                for (tname, _, _, _) in &assigns {
                    if let Some((_, ridx)) = res_vars.iter().rev().find(|(n, _)| n == tname) {
                        if !mutated_params.iter().any(|(n, _)| n == tname) {
                            mutated_params.push((tname.clone(), *ridx));
                        }
                    }
                }

                for (pname, ridx) in mutated_params {
                    let res = &self.spec.resources[ridx];
                    let rules_for_r: Vec<_> = single_res_rules
                        .iter()
                        .filter(|(_, _, _, rr, _)| *rr == ridx)
                        .collect();
                    if rules_for_r.is_empty() {
                        continue;
                    }

                    for (_, rule_name, rule_var, _, rule_body) in &rules_for_r {
                        let mut s = Solver::new();
                        // Allocate Skolem pre-state for `pname`
                        let pre_state = if !res.states.is_empty() {
                            let v = s.fresh_int();
                            Self::assert_domain(&mut s, v, res.states.len());
                            Some(LinExpr::var(v))
                        } else {
                            None
                        };
                        let mut pre_fields: Vec<(String, Val)> = Vec::new();
                        for f in &res.fields {
                            let val = match f.ty {
                                ValueType::Bool => Val::Bool(BoolExpr::Var(s.fresh_bool())),
                                _ => Val::Int(LinExpr::var(s.fresh_int())),
                            };
                            pre_fields.push((f.name.clone(), val));
                        }
                        // Allocate scalar params (int / bool / key)
                        let mut scalar_params: Vec<(String, Val)> = Vec::new();
                        for p in &params {
                            match p.ty {
                                ValueType::Int | ValueType::Key => {
                                    scalar_params.push((p._name.clone(), Val::Int(LinExpr::var(s.fresh_int()))));
                                }
                                ValueType::Bool => {
                                    scalar_params.push((p._name.clone(), Val::Bool(BoolExpr::Var(s.fresh_bool()))));
                                }
                                _ => {}
                            }
                        }

                        // Assert pre-state invariants for all single-resource rules on R
                        for (_, _, rv, _, rb) in &rules_for_r {
                            if let Some(Val::Bool(b)) = Self::eval_skolem_expr(
                                rb,
                                rv,
                                ridx,
                                &pre_state,
                                &pre_fields,
                                &scalar_params,
                            ) {
                                s.assert(b);
                            }
                        }

                        // Assert event handler state guard if applicable
                        if let Some((ref ev_p, sidx)) = init_st {
                            if ev_p == &pname {
                                if let Some(ref st_lin) = pre_state {
                                    s.assert(BoolExpr::eq_lin(st_lin, &LinExpr::constant(sidx as i64)));
                                }
                            }
                        }

                        // Assert path conditions (`assume` and `if` branch guards)
                        for (cond, expected) in &path_conds {
                            if let Some(Val::Bool(b)) = Self::eval_skolem_expr(
                                cond,
                                &pname,
                                ridx,
                                &pre_state,
                                &pre_fields,
                                &scalar_params,
                            ) {
                                s.assert(if *expected { b } else { BoolExpr::not(b) });
                            }
                        }

                        // Symbolically apply assignments along the path to compute post-state
                        let mut post_state = pre_state.clone();
                        let mut post_fields = pre_fields.clone();
                        let mut last_loc = SrcLoc { line: 1, col: 1, file: 0 };
                        let mut applied_any = false;
                        for (tname, fname, val_expr, loc) in &assigns {
                            if tname != &pname {
                                continue;
                            }
                            last_loc = *loc;
                            if fname == "state" {
                                if let Some(Val::Int(nv)) = Self::eval_skolem_expr(
                                    val_expr,
                                    &pname,
                                    ridx,
                                    &post_state,
                                    &post_fields,
                                    &scalar_params,
                                ) {
                                    post_state = Some(nv);
                                    applied_any = true;
                                }
                            } else if let Some(fpos) =
                                post_fields.iter().position(|(n, _)| n == fname)
                            {
                                if let Some(nv) = Self::eval_skolem_expr(
                                    val_expr,
                                    &pname,
                                    ridx,
                                    &post_state,
                                    &post_fields,
                                    &scalar_params,
                                ) {
                                    post_fields[fpos].1 = nv;
                                    applied_any = true;
                                }
                            }
                        }
                        if !applied_any {
                            continue;
                        }

                        // Check if ¬rule_body(post_state) is satisfiable (unbounded inductive check!)
                        let Some(Val::Bool(post_inv)) = Self::eval_skolem_expr(
                            rule_body,
                            rule_var,
                            ridx,
                            &post_state,
                            &post_fields,
                            &scalar_params,
                        ) else {
                            continue;
                        };
                        s.assert(BoolExpr::not(post_inv));
                        let violation = s.check_sat();
                        if matches!(violation, SatResult::Unknown) {
                            self.report_inconclusive(
                                &subject,
                                Some(&branch_label),
                                last_loc,
                                &format!("inductive invariant (rule '{}')", rule_name),
                            );
                        }
                        if let SatResult::Sat(m) = violation {
                            let pre_snap =
                                Self::fmt_skolem_snap(&m, res, &pre_state, &pre_fields);
                            let post_snap =
                                Self::fmt_skolem_snap(&m, res, &post_state, &post_fields);
                            self.report(
                                "INVARIANT_VIOLATION",
                                &subject,
                                Some(&branch_label),
                                last_loc,
                                &format!(
                                    "Unbounded inductive check failed: '{}' can transition '{}' from a valid pre-state into a post-state violating rule '{}'. Add a guard (`assume` / `if`) or fix the mutation.",
                                    subject, res.name, rule_name
                                ),
                                Some(format!(
                                    "{{\"rule\":{},\"resource\":{},\"pre\":{},\"post\":{}}}",
                                    json_escape_str(rule_name),
                                    json_escape_str(&res.name),
                                    pre_snap,
                                    post_snap
                                )),
                            );
                        }
                    }
                }
            }
        }
    }

    fn is_pure_single_res_expr(e: &Expr, var: &str) -> bool {
        match &e.kind {
            ExprKind::IntLit(_) | ExprKind::BoolLit(_) => true,
            ExprKind::Ident { name, state_val_idx, .. } => name == var || state_val_idx.is_some(),
            ExprKind::Field { target, .. } => Self::is_pure_single_res_expr(target, var),
            ExprKind::Unary { operand, .. } => Self::is_pure_single_res_expr(operand, var),
            ExprKind::Binary { lhs, rhs, .. } => {
                Self::is_pure_single_res_expr(lhs, var) && Self::is_pure_single_res_expr(rhs, var)
            }
            _ => false,
        }
    }

    fn collect_exec_paths(
        &self,
        stmts: &[Stmt],
        mut conds: Vec<(Expr, bool)>,
        mut assigns: Vec<(String, String, Expr, SrcLoc)>,
        mut res_vars: Vec<(String, usize)>,
        out: &mut Vec<(
            Vec<(Expr, bool)>,
            Vec<(String, String, Expr, SrcLoc)>,
            Vec<(String, usize)>,
        )>,
    ) {
        if out.len() >= 32 {
            return;
        }
        for (idx, st) in stmts.iter().enumerate() {
            match &st.kind {
                StmtKind::Assume { cond } => conds.push((cond.clone(), true)),
                StmtKind::Assign {
                    target_name,
                    field_name,
                    value,
                } => assigns.push((target_name.clone(), field_name.clone(), value.clone(), st.loc)),
                StmtKind::Query {
                    var_name: Some(v),
                    res_name,
                    ..
                }
                | StmtKind::Create {
                    var_name: Some(v),
                    res_name,
                    ..
                }
                | StmtKind::Upsert {
                    var_name: Some(v),
                    res_name,
                    ..
                } => {
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        res_vars.push((v.clone(), ridx));
                    }
                }
                StmtKind::ForQuery {
                    var_name,
                    res_name,
                    body,
                    ..
                } => {
                    let mut rv = res_vars.clone();
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        rv.push((var_name.clone(), ridx));
                    }
                    let mut rest = body.clone();
                    rest.extend_from_slice(&stmts[idx + 1..]);
                    self.collect_exec_paths(&rest, conds, assigns, rv, out);
                    return;
                }
                StmtKind::Tx { body, .. } => {
                    // Flatten tx into the current path (tx is atomic, not a branch)
                    let mut rest = body.clone();
                    rest.extend_from_slice(&stmts[idx + 1..]);
                    self.collect_exec_paths(&rest, conds, assigns, res_vars, out);
                    return;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let tail = &stmts[idx + 1..];
                    let mut c1 = conds.clone();
                    c1.push((cond.clone(), true));
                    let mut s1 = then_body.clone();
                    s1.extend_from_slice(tail);
                    self.collect_exec_paths(&s1, c1, assigns.clone(), res_vars.clone(), out);

                    let mut c2 = conds;
                    c2.push((cond.clone(), false));
                    let mut s2 = else_body.clone();
                    s2.extend_from_slice(tail);
                    self.collect_exec_paths(&s2, c2, assigns, res_vars, out);
                    return;
                }
                _ => {}
            }
        }
        out.push((conds, assigns, res_vars));
    }

    fn eval_skolem_expr(
        e: &Expr,
        target_var: &str,
        target_ridx: usize,
        st_lin: &Option<LinExpr>,
        fields: &[(String, Val)],
        scalars: &[(String, Val)],
    ) -> Option<Val> {
        match &e.kind {
            ExprKind::IntLit(n) => Some(Val::Int(LinExpr::constant(*n))),
            ExprKind::BoolLit(b) => Some(Val::Bool(if *b { BoolExpr::True } else { BoolExpr::False })),
            ExprKind::Ident {
                name,
                state_res_idx,
                state_val_idx,
                ..
            } => {
                if let (Some(r), Some(sv)) = (state_res_idx, state_val_idx) {
                    if *r == target_ridx {
                        return Some(Val::Int(LinExpr::constant(*sv as i64)));
                    }
                }
                scalars.iter().find(|(n, _)| n == name).map(|(_, v)| v.clone())
            }
            ExprKind::Field { target, field, .. } => {
                if let ExprKind::Ident { name, .. } = &target.kind {
                    if name == target_var {
                        if field == "state" {
                            return st_lin.clone().map(Val::Int);
                        }
                        return fields.iter().find(|(n, _)| n == field).map(|(_, v)| v.clone());
                    }
                }
                None
            }
            ExprKind::Unary { op, operand } => {
                let v = Self::eval_skolem_expr(operand, target_var, target_ridx, st_lin, fields, scalars)?;
                match op {
                    UnaryOp::Not => Some(Val::Bool(BoolExpr::not(v.into_bool()))),
                    UnaryOp::Neg => Some(Val::Int(v.into_int().scale(-1))),
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let l = Self::eval_skolem_expr(lhs, target_var, target_ridx, st_lin, fields, scalars)?;
                let r = Self::eval_skolem_expr(rhs, target_var, target_ridx, st_lin, fields, scalars)?;
                match op {
                    BinaryOp::Add => Some(Val::Int(l.into_int().add(&r.into_int()))),
                    BinaryOp::Sub => Some(Val::Int(l.into_int().sub(&r.into_int()))),
                    BinaryOp::Mul => {
                        let li = l.into_int();
                        let ri = r.into_int();
                        if li.terms.is_empty() {
                            Some(Val::Int(ri.scale_by_constant(&li)))
                        } else if ri.terms.is_empty() {
                            Some(Val::Int(li.scale_by_constant(&ri)))
                        } else {
                            None
                        }
                    }
                    BinaryOp::Eq => match (l, r) {
                        (Val::Int(a), Val::Int(b)) => Some(Val::Bool(BoolExpr::eq_lin(&a, &b))),
                        (Val::Bool(a), Val::Bool(b)) => Some(Val::Bool(BoolExpr::and(vec![
                            BoolExpr::implies(a.clone(), b.clone()),
                            BoolExpr::implies(b, a),
                        ]))),
                        _ => None,
                    },
                    BinaryOp::Neq => match (l, r) {
                        (Val::Int(a), Val::Int(b)) => Some(Val::Bool(BoolExpr::neq_lin(&a, &b))),
                        (Val::Bool(a), Val::Bool(b)) => Some(Val::Bool(BoolExpr::not(BoolExpr::and(vec![
                            BoolExpr::implies(a.clone(), b.clone()),
                            BoolExpr::implies(b, a),
                        ])))),
                        _ => None,
                    },
                    BinaryOp::Lt => Some(Val::Bool(BoolExpr::lt(&l.into_int(), &r.into_int()))),
                    BinaryOp::Le => Some(Val::Bool(BoolExpr::le(&l.into_int(), &r.into_int()))),
                    BinaryOp::Gt => Some(Val::Bool(BoolExpr::gt(&l.into_int(), &r.into_int()))),
                    BinaryOp::Ge => Some(Val::Bool(BoolExpr::ge(&l.into_int(), &r.into_int()))),
                    BinaryOp::And => Some(Val::Bool(BoolExpr::and(vec![l.into_bool(), r.into_bool()]))),
                    BinaryOp::Or => Some(Val::Bool(BoolExpr::or(vec![l.into_bool(), r.into_bool()]))),
                    BinaryOp::Implies => Some(Val::Bool(BoolExpr::implies(l.into_bool(), r.into_bool()))),
                }
            }
            _ => None,
        }
    }

    fn fmt_skolem_snap(
        m: &Model,
        res: &ResourceDecl,
        st_lin: &Option<LinExpr>,
        fields: &[(String, Val)],
    ) -> String {
        let mut parts = Vec::new();
        if let Some(ref sl) = st_lin {
            let sv = Self::eval_model_lin(m, sl) as usize;
            let sname = res.states.get(sv).map(|s| s.as_str()).unwrap_or("?");
            parts.push(format!("\"state\":{}", json_escape_str(sname)));
        }
        for (fname, val) in fields {
            let vstr = match val {
                Val::Int(l) => Self::eval_model_lin(m, l).to_string(),
                Val::Bool(b) => Self::eval_model_bool(m, b).to_string(),
            };
            parts.push(format!("{}:{}", json_escape_str(fname), vstr));
        }
        format!("{{{}}}", parts.join(","))
    }

    /* ---- Check 6: Multi-Step Concurrent Interleavings (TOCTOU) & Liveness (~>) ---- */

    fn verify_interleavings_and_liveness(&mut self) {
        // 6a. Collect all state-mutating / deleting flows per resource type
        let mut res_mutators: Vec<(usize, String, String)> = Vec::new(); // (ridx, flow_name, effect_desc)
        let mut transition_edges: Vec<Vec<(usize, usize)>> =
            vec![Vec::new(); self.spec.resources.len()];

        for act in &self.spec.actions {
            for br in &act.branches {
                if br.body.is_empty() {
                    continue;
                }
                let fl = format!("{} :: on {}", act.name, br.category.as_str());
                let mut state_writes = Vec::new();
                Self::collect_state_effects(&act.params, &br.body, &mut state_writes);
                for (ridx, opt_from, opt_to, is_del) in state_writes {
                    if is_del {
                        res_mutators.push((ridx, fl.clone(), "deletes resource".to_string()));
                    } else if let Some(to_st) = opt_to {
                        let st_name = self.spec.resources[ridx].states[to_st].clone();
                        res_mutators.push((ridx, fl.clone(), format!("sets state = {}", st_name)));
                        if let Some(f_st) = opt_from {
                            transition_edges[ridx].push((f_st, to_st));
                        } else {
                            for s in 0..self.spec.resources[ridx].states.len() {
                                if s != to_st {
                                    transition_edges[ridx].push((s, to_st));
                                }
                            }
                        }
                    }
                }
            }
        }
        for ev in &self.spec.events {
            let p0_ridx = ev.params.first().and_then(|p| match p.ty {
                ValueType::Resource { res_idx, .. } => res_idx,
                _ => None,
            });
            for h in &ev.handlers {
                if h.body.is_empty() {
                    continue;
                }
                let fl = format!("{} :: on {}", ev.name, h.state_name);
                let mut state_writes = Vec::new();
                Self::collect_state_effects(&ev.params, &h.body, &mut state_writes);
                for (ridx, _, opt_to, is_del) in state_writes {
                    if is_del {
                        res_mutators.push((ridx, fl.clone(), "deletes resource".to_string()));
                    } else if let Some(to_st) = opt_to {
                        let st_name = self.spec.resources[ridx].states[to_st].clone();
                        res_mutators.push((ridx, fl.clone(), format!("sets state = {}", st_name)));
                        if Some(ridx) == p0_ridx {
                            if let Some(f_st) = h.state_idx {
                                transition_edges[ridx].push((f_st, to_st));
                            }
                        } else {
                            for s in 0..self.spec.resources[ridx].states.len() {
                                if s != to_st {
                                    transition_edges[ridx].push((s, to_st));
                                }
                            }
                        }
                    }
                }
            }
        }

        // 6b. Multi-step TOCTOU Interleaving check:
        // If Flow A checks/assumes `p.state` BEFORE a remote `call` yield point, and then mutates `p`
        // AFTER the yield point without re-checking `p.state` inside the post-yield `tx`,
        // AND some Flow B can mutate/delete resource `R` during the yield -> TOCTOU_INTERLEAVING_BUG!
        for aidx in 0..self.spec.actions.len() {
            let act_name = self.spec.actions[aidx].name.clone();
            let params = self.spec.actions[aidx].params.clone();
            let branches = self.spec.actions[aidx].branches.clone();
            for br in &branches {
                if br.body.is_empty() {
                    continue;
                }
                let br_label = format!("on {}", br.category.as_str());
                let mut checked_before_yield: Vec<String> = Vec::new();
                let mut yield_call: Option<String> = None;
                for st in &br.body {
                    match &st.kind {
                        StmtKind::Assume { cond } => {
                            if yield_call.is_none() {
                                Self::collect_checked_state_vars(cond, &mut checked_before_yield);
                            }
                        }
                        StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                            if yield_call.is_none() {
                                yield_call = Some(callee.clone());
                            }
                        }
                        StmtKind::Tx { body, .. } => {
                            if let Some(ref ycallee) = yield_call {
                                let mut rechecked = Vec::new();
                                for inner in body {
                                    if let StmtKind::Assume { cond } = &inner.kind {
                                        Self::collect_checked_state_vars(cond, &mut rechecked);
                                    }
                                    if let StmtKind::If { cond, .. } = &inner.kind {
                                        Self::collect_checked_state_vars(cond, &mut rechecked);
                                    }
                                }
                                for inner in body {
                                    let mutated_var = match &inner.kind {
                                        StmtKind::Assign { target_name, .. } => Some(target_name.as_str()),
                                        StmtKind::Delete { target_name, by_key: None } => Some(target_name.as_str()),
                                        _ => None,
                                    };
                                    if let Some(mv) = mutated_var {
                                        if checked_before_yield.iter().any(|v| v == mv)
                                            && !rechecked.iter().any(|v| v == mv)
                                        {
                                            if let Some(ValueType::Resource { name: rname, res_idx: Some(ridx) }) =
                                                params.iter().find(|p| p._name == mv).map(|p| &p.ty)
                                            {
                                                if let Some((_, other_flow, eff)) = res_mutators
                                                    .iter()
                                                    .find(|(rr, _, _)| rr == ridx)
                                                {
                                                    self.report(
                                                        "TOCTOU_INTERLEAVING_BUG",
                                                        &act_name,
                                                        Some(&br_label),
                                                        inner.loc,
                                                        &format!(
                                                            "Stale state check on '{}' ({}) across remote call '{}': '{}' can interleave ({}) before this `tx` runs. Re-check '{}.state' inside the `tx`.",
                                                            mv, rname, ycallee, other_flow, eff, mv
                                                        ),
                                                        Some(format!(
                                                            "{{\"resource\":{},\"trace\":[\"1. {} checks {}.state\",\"2. {} yields at call {}\",\"3. {} interleaves ({})\",\"4. {} mutates {} under stale state\"]}}",
                                                            json_escape_str(rname),
                                                            act_name, mv,
                                                            act_name, ycallee,
                                                            other_flow, eff,
                                                            act_name, mv
                                                        )),
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        // 6c. TLA+-style Liveness Model Checker (`liveness L { Res: From ~> T1 | T2 }`)
        let liveness_rules = self.spec.liveness.clone();
        for lv in liveness_rules {
            let (Some(ridx), Some(from_idx)) = (lv.res_idx, lv.from_state_idx) else {
                continue;
            };
            if lv.target_state_idxs.is_empty() {
                continue;
            }
            let n_states = self.spec.resources[ridx].states.len();
            let edges = &transition_edges[ridx];

            // Reverse BFS: which states can reach ANY target state?
            let mut can_reach = vec![false; n_states];
            let mut q = std::collections::VecDeque::new();
            for &t in &lv.target_state_idxs {
                can_reach[t] = true;
                q.push_back(t);
            }
            while let Some(cur) = q.pop_front() {
                for &(u, v) in edges {
                    if v == cur && !can_reach[u] {
                        can_reach[u] = true;
                        q.push_back(u);
                    }
                }
            }

            // Forward BFS from `from_idx` (stopping at targets) to find any reachable trap state
            let mut visited = vec![false; n_states];
            let mut parent: Vec<Option<usize>> = vec![None; n_states];
            let mut fq = std::collections::VecDeque::new();
            visited[from_idx] = true;
            fq.push_back(from_idx);
            let mut trap: Option<usize> = None;
            while let Some(u) = fq.pop_front() {
                if !can_reach[u] {
                    trap = Some(u);
                    break;
                }
                if lv.target_state_idxs.contains(&u) {
                    continue;
                }
                for &(a, b) in edges {
                    if a == u && !visited[b] {
                        visited[b] = true;
                        parent[b] = Some(u);
                        fq.push_back(b);
                    }
                }
            }

            if let Some(trap_idx) = trap {
                let mut trace = Vec::new();
                let mut cur = Some(trap_idx);
                while let Some(x) = cur {
                    trace.push(self.spec.resources[ridx].states[x].clone());
                    cur = parent[x];
                }
                trace.reverse();
                let targets_str = lv.target_states.join(" | ");
                let trap_name = self.spec.resources[ridx].states[trap_idx].clone();
                self.report(
                    "LIVENESS_VIOLATION",
                    &lv.name,
                    None,
                    lv.loc,
                    &format!(
                        "Liveness '{}' ({}: {} ~> {}) violated: state '{}' is reachable with no path to {{{}}}.",
                        lv.name, lv.res_name, lv.from_state, targets_str, trap_name, targets_str
                    ),
                    Some(format!(
                        "{{\"resource\":{},\"from\":{},\"targets\":[{}],\"trap_state\":{},\"trace\":[{}]}}",
                        json_escape_str(&lv.res_name),
                        json_escape_str(&lv.from_state),
                        lv.target_states.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(","),
                        json_escape_str(&trap_name),
                        trace.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(",")
                    )),
                );
            }
        }
    }

    fn collect_checked_state_vars(e: &Expr, out: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Field { target, field, .. } if field == "state" => {
                if let ExprKind::Ident { name, .. } = &target.kind {
                    if !out.contains(name) {
                        out.push(name.clone());
                    }
                }
            }
            ExprKind::Unary { operand, .. } => Self::collect_checked_state_vars(operand, out),
            ExprKind::Binary { lhs, rhs, .. } => {
                Self::collect_checked_state_vars(lhs, out);
                Self::collect_checked_state_vars(rhs, out);
            }
            _ => {}
        }
    }

    fn collect_state_effects(
        params: &[ParamDecl],
        stmts: &[Stmt],
        out: &mut Vec<(usize, Option<usize>, Option<usize>, bool)>,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Assign {
                    target_name,
                    field_name,
                    value,
                } if field_name == "state" => {
                    if let Some(ValueType::Resource {
                        res_idx: Some(ridx),
                        ..
                    }) = params.iter().find(|p| &p._name == target_name).map(|p| &p.ty)
                    {
                        if let ExprKind::Ident {
                            state_val_idx: Some(to_st),
                            ..
                        } = value.kind
                        {
                            out.push((*ridx, None, Some(to_st), false));
                        }
                    }
                }
                StmtKind::Delete { target_name, by_key } => {
                    if by_key.is_none() {
                        if let Some(ValueType::Resource {
                            res_idx: Some(ridx),
                            ..
                        }) = params.iter().find(|p| &p._name == target_name).map(|p| &p.ty)
                        {
                            out.push((*ridx, None, None, true));
                        }
                    }
                }
                StmtKind::Tx { body, .. } => Self::collect_state_effects(params, body, out),
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    Self::collect_state_effects(params, then_body, out);
                    Self::collect_state_effects(params, else_body, out);
                }
                _ => {}
            }
        }
    }

    /* ---- Check 7: Column Indexing & Slow-Read Detection (B-tree leftmost-prefix matching) ---- */

    fn verify_indexes_and_reads(&mut self) {
        let mut queries: Vec<(String, String, String, Vec<String>, SrcLoc)> = Vec::new();
        for act in &self.spec.actions {
            for br in &act.branches {
                if br.body.is_empty() {
                    continue;
                }
                let bl = format!("on {}", br.category.as_str());
                Self::collect_queries(&act.name, &bl, &br.body, &mut queries);
            }
        }
        for ev in &self.spec.events {
            for h in &ev.handlers {
                if h.body.is_empty() {
                    continue;
                }
                let bl = format!("on {}", h.state_name);
                Self::collect_queries(&ev.name, &bl, &h.body, &mut queries);
            }
        }

        for (subject, branch_label, res_name, filter_cols, loc) in queries {
            let Some(res) = self.spec.resources.iter().find(|r| r.name == res_name) else {
                continue;
            };
            // Skip synthetic `delete Res by(param)` when `param` is an opaque PK not declared as a field on `res`
            if filter_cols.len() == 1
                && filter_cols[0] != "state"
                && !res.fields.iter().any(|f| f.name == filter_cols[0])
            {
                continue;
            }
            // Deduplicate filter columns preserving order
            let mut uniq_cols: Vec<String> = Vec::new();
            for c in &filter_cols {
                if !uniq_cols.contains(c) {
                    uniq_cols.push(c.clone());
                }
            }
            if uniq_cols.is_empty() {
                self.report(
                    "UNINDEXED_QUERY",
                    &subject,
                    Some(&branch_label),
                    loc,
                    &format!(
                        "Unfiltered `query {}` in '{} :: {}' performs a full table scan.",
                        res_name, subject, branch_label
                    ),
                    Some(format!(
                        "{{\"resource\":{},\"filter_columns\":[],\"scan_type\":\"full_table_scan\"}}",
                        json_escape_str(&res_name)
                    )),
                );
                continue;
            }

            // Compute best B-tree leftmost-prefix coverage across all declared indexes on `res`.
            // For equality predicates on `uniq_cols`, an index `(c0, c1, c2)` matches prefix length `k`
            // where `c0..ck` are all in `uniq_cols` (order-independent for equality filters).
            let mut best_matched = 0usize;
            let mut best_idx_cols: Option<Vec<String>> = None;
            for ix in &res.indexes {
                let mut matched = 0usize;
                for col in &ix.columns {
                    if uniq_cols.contains(col) {
                        matched += 1;
                    } else {
                        break; // B-tree leftmost-prefix stops at the first unqueried leading column!
                    }
                }
                if matched > best_matched {
                    best_matched = matched;
                    best_idx_cols = Some(ix.columns.clone());
                }
            }

            let existing_str: Vec<String> = res
                .indexes
                .iter()
                .map(|ix| format!("({})", ix.columns.join(", ")))
                .collect();
            let suggested = format!("index ({})", uniq_cols.join(", "));

            if best_matched == 0 {
                self.report(
                    "UNINDEXED_QUERY",
                    &subject,
                    Some(&branch_label),
                    loc,
                    &format!(
                        "Potentially slow read: `query {} by({})` has no matching leftmost-prefix index (full table scan). Add `{}` to `resource {}`.",
                        res_name,
                        uniq_cols.join(", "),
                        suggested,
                        res_name
                    ),
                    Some(format!(
                        "{{\"resource\":{},\"query_columns\":[{}],\"existing_indexes\":[{}],\"suggested\":{},\"scan_type\":\"full_table_scan\"}}",
                        json_escape_str(&res_name),
                        uniq_cols.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(","),
                        existing_str.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(","),
                        json_escape_str(&suggested)
                    )),
                );
            } else if best_matched < uniq_cols.len() {
                let best_desc = best_idx_cols
                    .map(|c| format!("({})", c.join(", ")))
                    .unwrap_or_default();
                self.report(
                    "PARTIAL_INDEX_SCAN",
                    &subject,
                    Some(&branch_label),
                    loc,
                    &format!(
                        "Partially indexed read: `query {} by({})` only matches {}/{} column(s) via index {}. Consider adding `{}`.",
                        res_name,
                        uniq_cols.join(", "),
                        best_matched,
                        uniq_cols.len(),
                        best_desc,
                        suggested
                    ),
                    Some(format!(
                        "{{\"resource\":{},\"query_columns\":[{}],\"best_index\":{},\"matched_prefix\":{},\"suggested\":{}}}",
                        json_escape_str(&res_name),
                        uniq_cols.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(","),
                        json_escape_str(&best_desc),
                        best_matched,
                        json_escape_str(&suggested)
                    )),
                );
            }
        }
    }

    fn collect_queries(
        subject: &str,
        branch: &str,
        stmts: &[Stmt],
        out: &mut Vec<(String, String, String, Vec<String>, SrcLoc)>,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Query {
                    res_name,
                    filter_cols,
                    ..
                } => {
                    out.push((
                        subject.to_string(),
                        branch.to_string(),
                        res_name.clone(),
                        filter_cols.clone(),
                        st.loc,
                    ));
                }
                StmtKind::ForQuery {
                    res_name,
                    filter_cols,
                    body,
                    ..
                } => {
                    out.push((
                        subject.to_string(),
                        branch.to_string(),
                        res_name.clone(),
                        filter_cols.clone(),
                        st.loc,
                    ));
                    Self::collect_queries(subject, branch, body, out);
                }
                StmtKind::Delete {
                    target_name,
                    by_key: Some(kexpr),
                } => {
                    if let ExprKind::Ident { name, .. } = &kexpr.kind {
                        out.push((
                            subject.to_string(),
                            branch.to_string(),
                            target_name.clone(),
                            vec![name.clone()],
                            st.loc,
                        ));
                    }
                }
                StmtKind::Tx { body, .. } => Self::collect_queries(subject, branch, body, out),
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    Self::collect_queries(subject, branch, then_body, out);
                    Self::collect_queries(subject, branch, else_body, out);
                }
                _ => {}
            }
        }
    }

    /* ---- Check 8: Production Reliability (Lock-Order Deadlocks, Dual-Write, Dangling Refs, Callee Faults) ---- */

    fn verify_reliability_checks(&mut self) {
        let n_res = self.spec.resources.len();
        let mut lock_adj: Vec<Vec<usize>> = vec![Vec::new(); n_res];
        let mut lock_edge_flows: Vec<(usize, usize, String, SrcLoc)> = Vec::new();

        // Collect all flows (actions + events)
        let mut all_flows: Vec<(String, String, Vec<ParamDecl>, Vec<Stmt>)> = Vec::new();
        for act in &self.spec.actions {
            for br in &act.branches {
                if br.body.is_empty() {
                    continue;
                }
                let bl = format!("on {}", br.category.as_str());
                all_flows.push((act.name.clone(), bl, act.params.clone(), br.body.clone()));
            }
        }
        for ev in &self.spec.events {
            for h in &ev.handlers {
                if h.body.is_empty() {
                    continue;
                }
                all_flows.push((
                    ev.name.clone(),
                    format!("on {}", h.state_name),
                    ev.params.clone(),
                    h.body.clone(),
                ));
            }
        }

        for (subject, branch_label, params, body) in &all_flows {
            let flow_label = format!("{} :: {}", subject, branch_label);

            // 8a. Lock-ordering edges (both multi-arg `locks(a, b)` and nested `tx locks(a) { tx locks(b) }`)
            let mut local_res: Vec<(String, usize)> = Vec::new();
            self.collect_lock_edges(
                &flow_label,
                params,
                &mut local_res,
                body,
                &[],
                &mut lock_adj,
                &mut lock_edge_flows,
            );

            // 8b. Dual-write / missing transactional outbox check
            let has_tx_write = Self::stmts_have_tx_write(body);
            if has_tx_write {
                let mut outside_spawns: Vec<(String, SrcLoc)> = Vec::new();
                Self::collect_spawns_outside_tx(body, false, &mut outside_spawns);
                for (ev_name, sloc) in outside_spawns {
                    self.report(
                        "DUAL_WRITE_HAZARD",
                        subject,
                        Some(branch_label),
                        sloc,
                        &format!(
                            "Dual-write hazard: '{}' is spawned outside the transaction that mutates DB state. A crash between DB commit and broker publish will drop the event; move `spawn {}` inside `tx` (transactional outbox).",
                            ev_name, ev_name
                        ),
                        Some(format!(
                            "{{\"flow\":{},\"event\":{},\"fix\":\"move spawn inside tx (transactional outbox)\"}}",
                            json_escape_str(&flow_label),
                            json_escape_str(&ev_name)
                        )),
                    );
                }
            }

            // 8c. Dangling foreign-key reference check on `delete`
            let mut local_res2: Vec<(String, usize)> = Vec::new();
            self.check_dangling_deletes(subject, branch_label, params, &mut local_res2, body);
        }

        // Detect cycles in the global lock-acquisition graph
        let mut color = vec![0u8; n_res];
        let mut stack = Vec::new();
        for start in 0..n_res {
            if color[start] != 0 {
                continue;
            }
            if let Some(cyc) = dfs_cycle(start, &lock_adj, &mut color, &mut stack) {
                let names: Vec<&str> = cyc
                    .iter()
                    .map(|&i| self.spec.resources[i].name.as_str())
                    .collect();
                let path = names.join(" -> ");
                let mut flows_involved: Vec<String> = Vec::new();
                let mut rep_loc = self.spec.resources[cyc[0]].loc;
                for w in cyc.windows(2) {
                    if let Some((_, _, fl, loc)) =
                        lock_edge_flows.iter().find(|(u, v, _, _)| *u == w[0] && *v == w[1])
                    {
                        rep_loc = *loc;
                        if !flows_involved.contains(fl) {
                            flows_involved.push(fl.clone());
                        }
                    }
                }
                self.report(
                    "LOCK_ORDER_DEADLOCK",
                    "Transactions",
                    None,
                    rep_loc,
                    &format!(
                        "Potential deadlock: inconsistent lock-acquisition order cycle ({}) across flows [{}]. Acquire resource locks in a consistent global order.",
                        path,
                        flows_involved.join(", ")
                    ),
                    Some(format!(
                        "{{\"cycle\":{},\"flows\":[{}]}}",
                        json_escape_str(&path),
                        flows_involved.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(",")
                    )),
                );
                break;
            }
        }

        // 8d. Unhandled callee custom fault propagation
        for aidx in 0..self.spec.actions.len() {
            let act_name = self.spec.actions[aidx].name.clone();
            let act_loc = self.spec.actions[aidx].loc;
            let act_calls = self.spec.actions[aidx].calls.clone();
            let act_handled_faults: Vec<String> = self.spec.actions[aidx]
                .branches
                .iter()
                .filter_map(|b| b.category.fault_name().map(|s| s.to_string()))
                .collect();

            // Collect all non-best-effort call targets from this action's branches (and header `calls`)
            let mut strict_calls: Vec<String> = Vec::new();
            let branches_clone = self.spec.actions[aidx].branches.clone();
            let mut has_any_body_call = false;
            for br in &branches_clone {
                Self::collect_strict_calls(&br.body, &mut strict_calls, &mut has_any_body_call);
            }
            if !has_any_body_call {
                strict_calls = act_calls.clone();
            }

            for callee_name in &strict_calls {
                let Some(callee) = self.spec.actions.iter().find(|a| a.name == *callee_name) else {
                    continue;
                };
                if callee.best_effort {
                    continue;
                }
                let callee_faults = callee.required_faults.clone();
                for f in callee_faults {
                    if !act_handled_faults.contains(&f) {
                        self.report(
                            "UNHANDLED_CALLEE_FAULT",
                            &act_name,
                            None,
                            act_loc,
                            &format!(
                                "Action '{}' calls '{}' which can fail with fault '{}', but '{}' does not handle `on {}`.",
                                act_name, callee_name, f, act_name, f
                            ),
                            Some(format!(
                                "{{\"caller\":{},\"callee\":{},\"unhandled_fault\":{}}}",
                                json_escape_str(&act_name),
                                json_escape_str(callee_name),
                                json_escape_str(&f)
                            )),
                        );
                    }
                }
            }
        }
    }

    fn collect_strict_calls(
        stmts: &[Stmt],
        out: &mut Vec<String>,
        saw_any: &mut bool,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Call { callee, best_effort, .. }
                | StmtKind::LetCall { callee, best_effort, .. } => {
                    *saw_any = true;
                    if !*best_effort && !out.contains(callee) {
                        out.push(callee.clone());
                    }
                }
                StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => {
                    Self::collect_strict_calls(body, out, saw_any);
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    Self::collect_strict_calls(then_body, out, saw_any);
                    Self::collect_strict_calls(else_body, out, saw_any);
                }
                _ => {}
            }
        }
    }

    fn resolve_lock_res_idx(
        &self,
        lock_name: &str,
        params: &[ParamDecl],
        local_res: &[(String, usize)],
    ) -> Option<usize> {
        if let Some((_, ridx)) = local_res.iter().rev().find(|(v, _)| v == lock_name) {
            return Some(*ridx);
        }
        if let Some(p) = params.iter().find(|p| p._name == lock_name) {
            if let ValueType::Resource {
                res_idx: Some(ridx),
                ..
            } = p.ty
            {
                return Some(ridx);
            }
        }
        self.spec.resources.iter().position(|r| r.name == lock_name)
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_lock_edges(
        &self,
        flow_label: &str,
        params: &[ParamDecl],
        local_res: &mut Vec<(String, usize)>,
        stmts: &[Stmt],
        outer_locks: &[usize],
        adj: &mut [Vec<usize>],
        edge_flows: &mut Vec<(usize, usize, String, SrcLoc)>,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Create { var_name: Some(v), res_name, .. }
                | StmtKind::Upsert { var_name: Some(v), res_name, .. }
                | StmtKind::Query { var_name: Some(v), res_name, .. } => {
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        local_res.push((v.clone(), ridx));
                    }
                }
                StmtKind::Tx { locks, body, .. } => {
                    let mut cur_held = outer_locks.to_vec();
                    for l in locks {
                        if let Some(ridx) = self.resolve_lock_res_idx(l, params, local_res) {
                            for &prev in &cur_held {
                                if prev != ridx && !adj[prev].contains(&ridx) {
                                    adj[prev].push(ridx);
                                    edge_flows.push((prev, ridx, flow_label.to_string(), st.loc));
                                }
                            }
                            if !cur_held.contains(&ridx) {
                                cur_held.push(ridx);
                            }
                        }
                    }
                    self.collect_lock_edges(flow_label, params, local_res, body, &cur_held, adj, edge_flows);
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.collect_lock_edges(flow_label, params, local_res, then_body, outer_locks, adj, edge_flows);
                    self.collect_lock_edges(flow_label, params, local_res, else_body, outer_locks, adj, edge_flows);
                }
                StmtKind::ForQuery {
                    var_name,
                    res_name,
                    body,
                    ..
                } => {
                    let saved = local_res.len();
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        local_res.push((var_name.clone(), ridx));
                    }
                    self.collect_lock_edges(flow_label, params, local_res, body, outer_locks, adj, edge_flows);
                    local_res.truncate(saved);
                }
                _ => {}
            }
        }
    }

    fn stmts_have_tx_write(stmts: &[Stmt]) -> bool {
        fn has_write(stmts: &[Stmt], in_tx: bool) -> bool {
            for st in stmts {
                match &st.kind {
                    StmtKind::Assign { .. }
                    | StmtKind::Create { .. }
                    | StmtKind::Upsert { .. }
                    | StmtKind::Delete { .. } => {
                        if in_tx {
                            return true;
                        }
                    }
                    StmtKind::Tx { body, .. } => {
                        if has_write(body, true) {
                            return true;
                        }
                    }
                    StmtKind::If {
                        then_body,
                        else_body,
                        ..
                    } => {
                        if has_write(then_body, in_tx) || has_write(else_body, in_tx) {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
            false
        }
        has_write(stmts, false)
    }

    fn collect_spawns_outside_tx(
        stmts: &[Stmt],
        in_tx: bool,
        out: &mut Vec<(String, SrcLoc)>,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Spawn { event_name, .. } if !in_tx => {
                    out.push((event_name.clone(), st.loc));
                }
                StmtKind::Tx { body, .. } => Self::collect_spawns_outside_tx(body, true, out),
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    Self::collect_spawns_outside_tx(then_body, in_tx, out);
                    Self::collect_spawns_outside_tx(else_body, in_tx, out);
                }
                _ => {}
            }
        }
    }

    fn check_dangling_deletes(
        &mut self,
        subject: &str,
        branch: &str,
        params: &[ParamDecl],
        local_res: &mut Vec<(String, usize)>,
        stmts: &[Stmt],
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Create { var_name: Some(v), res_name, .. }
                | StmtKind::Upsert { var_name: Some(v), res_name, .. }
                | StmtKind::Query { var_name: Some(v), res_name, .. } => {
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        local_res.push((v.clone(), ridx));
                    }
                }
                StmtKind::Tx { body, .. } => {
                    // Collect all deleted resource indices inside this tx
                    let mut deleted_in_tx: Vec<(usize, SrcLoc)> = Vec::new();
                    self.collect_deleted_res_in_block(params, local_res, body, &mut deleted_in_tx);
                    for &(del_ridx, dloc) in &deleted_in_tx {
                        let del_name = self.spec.resources[del_ridx].name.clone();
                        // Check if any OTHER resource holds a `ref <del_name>` field and is not also deleted in this tx
                        let mut dangling: Vec<(String, String)> = Vec::new();
                        for (other_idx, other_r) in self.spec.resources.iter().enumerate() {
                            if other_idx == del_ridx {
                                continue;
                            }
                            if deleted_in_tx.iter().any(|(d, _)| *d == other_idx) {
                                continue;
                            }
                            for f in &other_r.fields {
                                if matches!(f.ty, ValueType::Resource { res_idx: Some(ri), .. } if ri == del_ridx) {
                                    dangling.push((other_r.name.clone(), f.name.clone()));
                                }
                            }
                        }
                        for (other_name, fname) in dangling {
                            self.report(
                                "DANGLING_REFERENCE",
                                subject,
                                Some(branch),
                                dloc,
                                &format!(
                                    "Deleting '{}' can leave dangling reference '{}.{}'. Also delete or detach '{}' in the same `tx`.",
                                    del_name, other_name, fname, other_name
                                ),
                                Some(format!(
                                    "{{\"deleted\":{},\"referencing_resource\":{},\"referencing_field\":{}}}",
                                    json_escape_str(&del_name),
                                    json_escape_str(&other_name),
                                    json_escape_str(&fname)
                                )),
                            );
                        }
                    }
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.check_dangling_deletes(subject, branch, params, local_res, then_body);
                    self.check_dangling_deletes(subject, branch, params, local_res, else_body);
                }
                StmtKind::ForQuery {
                    var_name,
                    res_name,
                    body,
                    ..
                } => {
                    let saved = local_res.len();
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        local_res.push((var_name.clone(), ridx));
                    }
                    self.check_dangling_deletes(subject, branch, params, local_res, body);
                    local_res.truncate(saved);
                }
                _ => {}
            }
        }
    }

    fn collect_deleted_res_in_block(
        &self,
        params: &[ParamDecl],
        local_res: &mut Vec<(String, usize)>,
        stmts: &[Stmt],
        out: &mut Vec<(usize, SrcLoc)>,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Create { var_name: Some(v), res_name, .. }
                | StmtKind::Upsert { var_name: Some(v), res_name, .. }
                | StmtKind::Query { var_name: Some(v), res_name, .. } => {
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        local_res.push((v.clone(), ridx));
                    }
                }
                StmtKind::Delete { target_name, by_key } => {
                    let ridx = if by_key.is_some() {
                        self.spec.resources.iter().position(|r| r.name == *target_name)
                    } else {
                        self.resolve_lock_res_idx(target_name, params, local_res)
                    };
                    if let Some(ri) = ridx {
                        out.push((ri, st.loc));
                    }
                }
                StmtKind::Tx { body, .. } => {
                    self.collect_deleted_res_in_block(params, local_res, body, out);
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.collect_deleted_res_in_block(params, local_res, then_body, out);
                    self.collect_deleted_res_in_block(params, local_res, else_body, out);
                }
                StmtKind::ForQuery {
                    var_name,
                    res_name,
                    body,
                    ..
                } => {
                    let saved = local_res.len();
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        local_res.push((var_name.clone(), ridx));
                    }
                    self.collect_deleted_res_in_block(params, local_res, body, out);
                    local_res.truncate(saved);
                }
                _ => {}
            }
        }
    }

    /* ---- Check 9: Operational Reliability (Timeout Budgets, Retry Storms, N+1 Loops) ---- */

    fn verify_operational_checks(&mut self) {
        // 9a. Timeout budget inversion (`caller.timeout_ms <= critical_path_ms`)
        for aidx in 0..self.spec.actions.len() {
            let act_name = self.spec.actions[aidx].name.clone();
            let act_loc = self.spec.actions[aidx].loc;
            let Some(caller_to) = self.spec.actions[aidx].timeout_ms else {
                continue;
            };
            let branches = self.spec.actions[aidx].branches.clone();
            for br in &branches {
                if br.body.is_empty() {
                    continue;
                }
                let (crit_ms, chain) = self.critical_path_ms(&br.body);
                if crit_ms > 0 && caller_to <= crit_ms {
                    let bl = format!("on {}", br.category.as_str());
                    self.report(
                        "TIMEOUT_BUDGET_EXCEEDED",
                        &act_name,
                        Some(&bl),
                        act_loc,
                        &format!(
                            "Action '{}' timeout ({}ms) is <= downstream critical-path budget ({}ms via [{}]). Increase caller timeout or reduce downstream timeouts/retries.",
                            act_name,
                            caller_to,
                            crit_ms,
                            chain.join(" + ")
                        ),
                        Some(format!(
                            "{{\"caller_timeout_ms\":{},\"downstream_critical_path_ms\":{},\"chain\":[{}]}}",
                            caller_to,
                            crit_ms,
                            chain.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(",")
                        )),
                    );
                }
            }
        }

        // 9b. Retry amplification across transitive call chains (actions AND events!)
        // Only flags genuine multiplicative retry storms (`retrying_hops >= 2` and `amp > 9`),
        // reporting once per `(root, deepest_retrying_callee)` so single-layer retries don't spam every leaf.
        let mut call_edges: Vec<(String, String, u32, SrcLoc)> = Vec::new();
        for act in &self.spec.actions {
            for br in &act.branches {
                Self::collect_call_retries(&act.name, &br.body, &mut call_edges);
            }
        }
        for ev in &self.spec.events {
            for h in &ev.handlers {
                Self::collect_call_retries(&ev.name, &h.body, &mut call_edges);
            }
        }
        // Deduplicate edges keeping max retries per (caller, callee)
        let mut dedup_edges: Vec<(String, String, u32, SrcLoc)> = Vec::new();
        for (u, v, r, loc) in call_edges {
            if let Some(existing) = dedup_edges.iter_mut().find(|(eu, ev, _, _)| *eu == u && *ev == v) {
                if r > existing.2 {
                    existing.2 = r;
                    existing.3 = loc;
                }
            } else {
                dedup_edges.push((u, v, r, loc));
            }
        }
        let mut reported_storms: Vec<(String, String)> = Vec::new();
        for act in &self.spec.actions {
            let mut visited = vec![act.name.clone()];
            self.dfs_retry_amp(
                &act.name,
                &act.name,
                1,
                0,
                &mut visited,
                &dedup_edges,
                act.loc,
                &mut reported_storms,
            );
        }
        for ev in &self.spec.events {
            let mut visited = vec![ev.name.clone()];
            self.dfs_retry_amp(
                &ev.name,
                &ev.name,
                1,
                0,
                &mut visited,
                &dedup_edges,
                ev.loc,
                &mut reported_storms,
            );
        }

        // 9c. N+1 query / RPC call inside `for ... in query` loops
        for aidx in 0..self.spec.actions.len() {
            let act_name = self.spec.actions[aidx].name.clone();
            let branches = self.spec.actions[aidx].branches.clone();
            for br in &branches {
                let bl = format!("on {}", br.category.as_str());
                self.check_n_plus_one(&act_name, &bl, &br.body, None);
            }
        }
        for eidx in 0..self.spec.events.len() {
            let ev_name = self.spec.events[eidx].name.clone();
            let handlers = self.spec.events[eidx].handlers.clone();
            for h in &handlers {
                let bl = format!("on {}", h.state_name);
                self.check_n_plus_one(&ev_name, &bl, &h.body, None);
            }
        }
    }

    fn critical_path_ms(&self, stmts: &[Stmt]) -> (u64, Vec<String>) {
        let mut total = 0u64;
        let mut chain = Vec::new();
        for st in stmts {
            match &st.kind {
                StmtKind::Call { callee, retries, .. }
                | StmtKind::LetCall { callee, retries, .. } => {
                    if let Some(target) = self.spec.actions.iter().find(|a| a.name == *callee) {
                        if let Some(tms) = target.timeout_ms {
                            let attempts = 1 + (*retries as u64);
                            let cost = tms.saturating_mul(attempts);
                            total = total.saturating_add(cost);
                            if *retries > 0 {
                                chain.push(format!("{}({}ms x{})", callee, tms, attempts));
                            } else {
                                chain.push(format!("{}({}ms)", callee, tms));
                            }
                        }
                    }
                }
                StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => {
                    let (sub, mut sc) = self.critical_path_ms(body);
                    total = total.saturating_add(sub);
                    chain.append(&mut sc);
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    let (t_ms, t_ch) = self.critical_path_ms(then_body);
                    let (e_ms, e_ch) = self.critical_path_ms(else_body);
                    if t_ms >= e_ms {
                        total = total.saturating_add(t_ms);
                        chain.extend(t_ch);
                    } else {
                        total = total.saturating_add(e_ms);
                        chain.extend(e_ch);
                    }
                }
                _ => {}
            }
        }
        (total, chain)
    }

    fn collect_call_retries(
        caller: &str,
        stmts: &[Stmt],
        out: &mut Vec<(String, String, u32, SrcLoc)>,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Call { callee, retries, .. }
                | StmtKind::LetCall { callee, retries, .. } => {
                    out.push((caller.to_string(), callee.clone(), *retries, st.loc));
                }
                StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => {
                    Self::collect_call_retries(caller, body, out);
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    Self::collect_call_retries(caller, then_body, out);
                    Self::collect_call_retries(caller, else_body, out);
                }
                _ => {}
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn dfs_retry_amp(
        &mut self,
        root: &str,
        cur: &str,
        amp: u64,
        retrying_hops: u32,
        path: &mut Vec<String>,
        edges: &[(String, String, u32, SrcLoc)],
        root_loc: SrcLoc,
        reported: &mut Vec<(String, String)>,
    ) {
        let mut has_further_retrying = false;
        for (u, v, retries, _) in edges {
            if u == cur && !path.contains(v) {
                let next_amp = amp.saturating_mul(1 + (*retries as u64));
                let next_hops = retrying_hops + if *retries > 0 { 1 } else { 0 };
                if *retries > 0 {
                    has_further_retrying = true;
                }
                path.push(v.clone());
                self.dfs_retry_amp(
                    root,
                    v,
                    next_amp,
                    next_hops,
                    path,
                    edges,
                    root_loc,
                    reported,
                );
                path.pop();
            }
        }
        // Only report at a node where a multiplicative retry storm (>= 2 retrying hops, > 9x)
        // has just been reached and no further retrying hop extends from here.
        if retrying_hops >= 2 && amp > 9 && !has_further_retrying && path.len() >= 2 {
            // Trim any trailing non-retrying hops so we report at the deepest retrying callee
            let mut last_retrying_idx = path.len() - 1;
            while last_retrying_idx >= 1 {
                let u = &path[last_retrying_idx - 1];
                let v = &path[last_retrying_idx];
                if edges.iter().any(|(eu, ev, r, _)| eu == u && ev == v && *r > 0) {
                    break;
                }
                last_retrying_idx -= 1;
            }
            let trimmed = &path[..=last_retrying_idx];
            let target = trimmed[last_retrying_idx].clone();
            let key = (root.to_string(), target);
            if !reported.contains(&key) {
                reported.push(key);
                let chain_str = trimmed.join(" -> ");
                self.report(
                    "RETRY_AMPLIFICATION",
                    root,
                    None,
                    root_loc,
                    &format!(
                        "Retry storm hazard: nested retries along ({}) amplify traffic by {}x ({} retrying layers, > 9x). Keep retries at a single outer boundary.",
                        chain_str, amp, retrying_hops
                    ),
                    Some(format!(
                        "{{\"chain\":{},\"amplification_factor\":{},\"retrying_layers\":{}}}",
                        json_escape_str(&chain_str),
                        amp,
                        retrying_hops
                    )),
                );
            }
        }
    }

    fn check_n_plus_one(
        &mut self,
        subject: &str,
        branch: &str,
        stmts: &[Stmt],
        in_loop_res: Option<&str>,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::ForQuery { res_name, body, .. } => {
                    self.check_n_plus_one(subject, branch, body, Some(res_name.as_str()));
                }
                StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                    if let Some(lres) = in_loop_res {
                        self.report(
                            "N_PLUS_ONE_LOOP",
                            subject,
                            Some(branch),
                            st.loc,
                            &format!(
                                "N+1 RPC bottleneck: calling '{}' inside `for ... in query {}` executes one remote call per row. Batch the call outside the loop.",
                                callee, lres
                            ),
                            Some(format!(
                                "{{\"loop_resource\":{},\"inner_op\":\"call\",\"target\":{}}}",
                                json_escape_str(lres),
                                json_escape_str(callee)
                            )),
                        );
                    }
                }
                StmtKind::Query { res_name, .. } => {
                    if let Some(lres) = in_loop_res {
                        self.report(
                            "N_PLUS_ONE_LOOP",
                            subject,
                            Some(branch),
                            st.loc,
                            &format!(
                                "N+1 DB query bottleneck: querying '{}' inside `for ... in query {}`. Use a batch query or join.",
                                res_name, lres
                            ),
                            Some(format!(
                                "{{\"loop_resource\":{},\"inner_op\":\"query\",\"target\":{}}}",
                                json_escape_str(lres),
                                json_escape_str(res_name)
                            )),
                        );
                    }
                }
                StmtKind::Tx { body, .. } => {
                    if let Some(lres) = in_loop_res {
                        self.report(
                            "N_PLUS_ONE_LOOP",
                            subject,
                            Some(branch),
                            st.loc,
                            &format!(
                                "N+1 transaction bottleneck: opening a `tx` inside `for ... in query {}` commits one transaction per row. Batch mutations into a single `tx`.",
                                lres
                            ),
                            Some(format!(
                                "{{\"loop_resource\":{},\"inner_op\":\"tx\"}}",
                                json_escape_str(lres)
                            )),
                        );
                    }
                    self.check_n_plus_one(subject, branch, body, in_loop_res);
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.check_n_plus_one(subject, branch, then_body, in_loop_res);
                    self.check_n_plus_one(subject, branch, else_body, in_loop_res);
                }
                _ => {}
            }
        }
    }

    /* ---- Check 10: Saga Compensation, SMT Dead Branches, Confused Deputy & PII Egress ---- */

    fn verify_advanced_checks(&mut self) {
        // 10a. Saga / Partial-Failure Compensation (`UNCOMPENSATED_PARTIAL_FAILURE`)
        // If an action's `on Ok` commits a local `tx` mutation BEFORE a cross-system `call`,
        // at least one timeout or fault branch must have a compensating body (rollback, state update, or recovery spawn).
        for aidx in 0..self.spec.actions.len() {
            let act = &self.spec.actions[aidx];
            let owner_sys = act.system_idx;
            let Some(ok_br) = act.branches.iter().find(|b| b.category == ErrorCategory::Ok) else {
                continue;
            };
            if let Some(remote_callee) = self.find_cross_call_after_tx_write(&ok_br.body, owner_sys) {
                let has_compensation = act.branches.iter().any(|b| {
                    matches!(b.category, ErrorCategory::Timeout | ErrorCategory::Fault(_))
                        && (!b.body.is_empty() || !b.spawns.is_empty())
                });
                if !has_compensation {
                    let act_name = act.name.clone();
                    let act_loc = act.loc;
                    self.report(
                        "UNCOMPENSATED_PARTIAL_FAILURE",
                        &act_name,
                        Some("on Timeout"),
                        act_loc,
                        &format!(
                            "Saga hazard: '{}' commits a local `tx` mutation before calling external '{}', but neither `on Timeout` nor any fault branch defines a compensation or recovery `spawn`.",
                            act_name, remote_callee
                        ),
                        Some(format!(
                            "{{\"action\":{},\"downstream_call\":{},\"missing\":\"compensation or recovery spawn on Timeout / fault branch\"}}",
                            json_escape_str(&act_name),
                            json_escape_str(&remote_callee)
                        )),
                    );
                }
            }
        }

        // 10b. SMT Dead-Branch Detection (`DEAD_BRANCH`)
        // Check every `if cond` branch under pre-state global rules + prior `assume` guards.
        for aidx in 0..self.spec.actions.len() {
            let act_name = self.spec.actions[aidx].name.clone();
            let params = self.spec.actions[aidx].params.clone();
            let branches = self.spec.actions[aidx].branches.clone();
            for br in &branches {
                if br.body.is_empty() {
                    continue;
                }
                let bl = format!("on {}", br.category.as_str());
                self.check_dead_if_branches(&act_name, &bl, &params, &br.body, &[]);
            }
        }
        for eidx in 0..self.spec.events.len() {
            let ev_name = self.spec.events[eidx].name.clone();
            let params = self.spec.events[eidx].params.clone();
            let handlers = self.spec.events[eidx].handlers.clone();
            for h in &handlers {
                if h.body.is_empty() {
                    continue;
                }
                let bl = format!("on {}", h.state_name);
                self.check_dead_if_branches(&ev_name, &bl, &params, &h.body, &[]);
            }
        }

        // 10c. Confused-Deputy / Privilege Escalation (`CONFUSED_DEPUTY`)
        // If `spec.relations` declares an `Actor -> R` ownership relation, and an action with a permission
        // mutates `p: R` (or calls a privileged system action with `p`) while allowing a non-Staff/non-InternalSystem
        // actor who holds NO `Actor -> R` relation to pass the permission -> CONFUSED_DEPUTY!
        let staff_gidx = self.spec.groups.iter().position(|g| g.name == "Staff" || g.name == "Admin");
        let internal_gidx = self.spec.groups.iter().position(|g| g.name == "InternalSystem");
        for aidx in 0..self.spec.actions.len() {
            let act_name = self.spec.actions[aidx].name.clone();
            let act_loc = self.spec.actions[aidx].loc;
            let params = self.spec.actions[aidx].params.clone();
            let branches = self.spec.actions[aidx].branches.clone();
            let perms_for_act: Vec<usize> = self
                .spec
                .permissions
                .iter()
                .enumerate()
                .filter(|(_, p)| p.action_idx == Some(aidx))
                .map(|(i, _)| i)
                .collect();
            if perms_for_act.is_empty() {
                continue;
            }
            let has_effects = branches.iter().any(|b| !b.body.is_empty());
            if !has_effects {
                continue;
            }

            for (pidx, p) in params.iter().enumerate() {
                let ValueType::Resource {
                    name: ref rname,
                    res_idx: Some(ridx),
                } = p.ty
                else {
                    continue;
                };
                // Find all `Actor -> R` relations in spec
                let rels_for_r: Vec<usize> = self
                    .spec
                    .relations
                    .iter()
                    .enumerate()
                    .filter(|(_, rel)| {
                        rel.left_type == ValueType::Actor
                            && matches!(rel.right_type, ValueType::Resource { res_idx: Some(ri), .. } if ri == ridx)
                    })
                    .map(|(i, _)| i)
                    .collect();
                if rels_for_r.is_empty() {
                    continue;
                }
                // Check via SMT if actor=0 (generic non-staff, non-internal actor) with NO relation to slot 0 of R
                // can still satisfy the action's permission!
                self.solver.push();
                if let Some(sg) = staff_gidx {
                    self.solver.assert(BoolExpr::not(BoolExpr::Var(self.actor_in_group[sg][0])));
                }
                if let Some(ig) = internal_gidx {
                    self.solver.assert(BoolExpr::not(BoolExpr::Var(self.actor_in_group[ig][0])));
                }
                for &rel_i in &rels_for_r {
                    self.solver.assert(BoolExpr::not(BoolExpr::Var(self.rel_holds[rel_i][0][0])));
                }
                // Evaluate permission(actor=0, param[pidx]=0, other params = fresh/0)
                let mut perm_disj = Vec::new();
                for &pi in &perms_for_act {
                    let perm = &self.spec.permissions[pi];
                    let mut env = Env::new();
                    env.push(&perm.param_names[0], Val::Int(LinExpr::constant(0)));
                    for (k, ap) in params.iter().enumerate() {
                        let pname = &perm.param_names[k + 1];
                        let val = match ap.ty {
                            ValueType::Bool => Val::Bool(BoolExpr::Var(self.solver.fresh_bool())),
                            ValueType::Resource { .. } => {
                                if k == pidx {
                                    Val::Int(LinExpr::constant(0))
                                } else {
                                    Val::Int(LinExpr::constant((k % self.opts.scope) as i64))
                                }
                            }
                            _ => Val::Int(LinExpr::var(self.solver.fresh_int())),
                        };
                        env.push(pname, val);
                    }
                    let b = self.eval_expr(&mut env, &perm.body).into_bool();
                    perm_disj.push(b);
                }
                self.solver.assert(BoolExpr::or(perm_disj));
                let unrelated_access = self.solver.check_sat();
                if matches!(unrelated_access, SatResult::Unknown) {
                    self.report_inconclusive(&act_name, None, act_loc, "confused-deputy");
                }
                if let SatResult::Sat(_) = unrelated_access {
                    self.report(
                        "CONFUSED_DEPUTY",
                        &act_name,
                        None,
                        act_loc,
                        &format!(
                            "Confused-deputy risk: a non-staff actor with no ownership/authorization relation to '{}' ({}) can invoke '{}' and mutate/access it.",
                            p._name, rname, act_name
                        ),
                        Some(format!(
                            "{{\"action\":{},\"param\":{},\"resource\":{},\"issue\":\"permission allows unrelated non-staff actor\"}}",
                            json_escape_str(&act_name),
                            json_escape_str(&p._name),
                            json_escape_str(rname)
                        )),
                    );
                }
                self.solver.pop();
            }
        }

        // 10d. PII / Sensitive Data Egress (`PII_EGRESS`)
        // Flag any call to an external system (not in `InternalSystem`) that passes a `pii`/`secret` field!
        let internal_gidx = self.spec.groups.iter().position(|g| g.name == "InternalSystem");
        for aidx in 0..self.spec.actions.len() {
            let act_name = self.spec.actions[aidx].name.clone();
            let params = self.spec.actions[aidx].params.clone();
            let branches = self.spec.actions[aidx].branches.clone();
            for br in &branches {
                let bl = format!("on {}", br.category.as_str());
                self.check_pii_egress(&act_name, &bl, &params, &br.body, internal_gidx);
            }
        }
        for eidx in 0..self.spec.events.len() {
            let ev_name = self.spec.events[eidx].name.clone();
            let params = self.spec.events[eidx].params.clone();
            let handlers = self.spec.events[eidx].handlers.clone();
            for h in &handlers {
                let bl = format!("on {}", h.state_name);
                self.check_pii_egress(&ev_name, &bl, &params, &h.body, internal_gidx);
            }
        }
    }

    fn find_cross_call_after_tx_write(
        &self,
        stmts: &[Stmt],
        owner_sys: Option<usize>,
    ) -> Option<String> {
        let mut seen_tx_write = false;
        for st in stmts {
            match &st.kind {
                StmtKind::Tx { body, .. } => {
                    if Self::stmts_have_tx_write(&[st.clone()]) {
                        seen_tx_write = true;
                    }
                    let _ = body;
                }
                StmtKind::Call { callee, best_effort, .. }
                | StmtKind::LetCall { callee, best_effort, .. } => {
                    if seen_tx_write && !*best_effort {
                        if let Some(target) = self.spec.actions.iter().find(|a| a.name == *callee) {
                            if !target.best_effort
                                && owner_sys.is_some()
                                && target.system_idx.is_some()
                                && owner_sys != target.system_idx
                            {
                                return Some(callee.clone());
                            }
                        }
                    }
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    if let Some(c) = self.find_cross_call_after_tx_write(then_body, owner_sys) {
                        return Some(c);
                    }
                    if let Some(c) = self.find_cross_call_after_tx_write(else_body, owner_sys) {
                        return Some(c);
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn check_dead_if_branches(
        &mut self,
        subject: &str,
        branch: &str,
        params: &[ParamDecl],
        stmts: &[Stmt],
        prior_assumes: &[Expr],
    ) {
        let mut assumes = prior_assumes.to_vec();
        for st in stmts {
            match &st.kind {
                StmtKind::Assume { cond } => assumes.push(cond.clone()),
                StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => {
                    self.check_dead_if_branches(subject, branch, params, body, &assumes);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    // Check satisfiability of `then` (assumes ∧ cond) and `else` (assumes ∧ ¬cond)
                    // on any resource param referenced by `cond`.
                    let mut checked_res = None;
                    for p in params {
                        if let ValueType::Resource { res_idx: Some(ridx), .. } = p.ty {
                            if Self::expr_mentions_ident(cond, &p._name) {
                                checked_res = Some((p._name.clone(), ridx));
                                break;
                            }
                        }
                    }
                    if let Some((pname, ridx)) = checked_res {
                        let res = &self.spec.resources[ridx];
                        let test_sat = |expect_true: bool| -> Option<SatResult> {
                            let mut s = Solver::new();
                            let pre_state = if !res.states.is_empty() {
                                let v = s.fresh_int();
                                Self::assert_domain(&mut s, v, res.states.len());
                                Some(LinExpr::var(v))
                            } else {
                                None
                            };
                            let mut pre_fields = Vec::new();
                            for f in &res.fields {
                                let val = match f.ty {
                                    ValueType::Bool => Val::Bool(BoolExpr::Var(s.fresh_bool())),
                                    _ => Val::Int(LinExpr::var(s.fresh_int())),
                                };
                                pre_fields.push((f.name.clone(), val));
                            }
                            let mut scalars = Vec::new();
                            for p in params {
                                match p.ty {
                                    ValueType::Int | ValueType::Key => {
                                        scalars.push((p._name.clone(), Val::Int(LinExpr::var(s.fresh_int()))));
                                    }
                                    ValueType::Bool => {
                                        scalars.push((p._name.clone(), Val::Bool(BoolExpr::Var(s.fresh_bool()))));
                                    }
                                    _ => {}
                                }
                            }
                            // Assert single-resource rules on R
                            for rule in &self.spec.rules {
                                if let ExprKind::Quant {
                                    is_forall: true,
                                    var_name,
                                    res_idx: Some(rr),
                                    body,
                                    ..
                                } = &rule.body.kind
                                {
                                    if *rr == ridx && Self::is_pure_single_res_expr(body, var_name) {
                                        if let Some(Val::Bool(b)) = Self::eval_skolem_expr(
                                            body, var_name, ridx, &pre_state, &pre_fields, &scalars,
                                        ) {
                                            s.assert(b);
                                        }
                                    }
                                }
                            }
                            for a in &assumes {
                                if let Some(Val::Bool(b)) = Self::eval_skolem_expr(
                                    a, &pname, ridx, &pre_state, &pre_fields, &scalars,
                                ) {
                                    s.assert(b);
                                }
                            }
                            let Val::Bool(cb) = Self::eval_skolem_expr(
                                cond, &pname, ridx, &pre_state, &pre_fields, &scalars,
                            )? else {
                                return None;
                            };
                            s.assert(if expect_true { cb } else { BoolExpr::not(cb) });
                            Some(s.check_sat())
                        };

                        let then_reachable = if then_body.is_empty() { None } else { test_sat(true) };
                        let else_reachable = if else_body.is_empty() { None } else { test_sat(false) };
                        if matches!(then_reachable, Some(SatResult::Unknown))
                            || matches!(else_reachable, Some(SatResult::Unknown))
                        {
                            self.report_inconclusive(subject, Some(branch), cond.loc, "dead-branch");
                        }
                        if matches!(then_reachable, Some(SatResult::Unsat)) {
                            self.report(
                                "DEAD_BRANCH",
                                subject,
                                Some(branch),
                                cond.loc,
                                "Unreachable `if` branch: condition is always `false` under global rules and prior `assume` guards.",
                                Some("{\"branch\":\"then\",\"reason\":\"condition unsatisfiable\"}".to_string()),
                            );
                        }
                        if matches!(else_reachable, Some(SatResult::Unsat)) {
                            self.report(
                                "DEAD_BRANCH",
                                subject,
                                Some(branch),
                                cond.loc,
                                "Unreachable `else` branch: `if` condition is always `true` under global rules and prior `assume` guards.",
                                Some("{\"branch\":\"else\",\"reason\":\"negated condition unsatisfiable\"}".to_string()),
                            );
                        }
                    }
                    let mut t_ass = assumes.clone();
                    t_ass.push(cond.clone());
                    self.check_dead_if_branches(subject, branch, params, then_body, &t_ass);
                    self.check_dead_if_branches(subject, branch, params, else_body, &assumes);
                }
                _ => {}
            }
        }
    }

    fn check_pii_egress(
        &mut self,
        subject: &str,
        branch: &str,
        params: &[ParamDecl],
        stmts: &[Stmt],
        internal_gidx: Option<usize>,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                    let is_external = self
                        .spec
                        .actions
                        .iter()
                        .find(|a| a.name == *callee)
                        .and_then(|a| a.system_idx)
                        .is_some_and(|sidx| {
                            let sys = &self.spec.systems[sidx];
                            match internal_gidx {
                                Some(ig) => !sys
                                    .group_idxs
                                    .iter()
                                    .any(|&g| self.spec.group_closure[g][ig]),
                                None => true,
                            }
                        });
                    if is_external {
                        for arg in args {
                            if let Some((rname, fname)) = self.find_pii_in_expr(arg, params) {
                                self.report(
                                    "PII_EGRESS",
                                    subject,
                                    Some(branch),
                                    arg.loc,
                                    &format!(
                                        "PII egress violation: sensitive field '{}.{}' is passed to external system action '{}'.",
                                        rname, fname, callee
                                    ),
                                    Some(format!(
                                        "{{\"resource\":{},\"pii_field\":{},\"external_callee\":{}}}",
                                        json_escape_str(&rname),
                                        json_escape_str(&fname),
                                        json_escape_str(callee)
                                    )),
                                );
                            }
                        }
                    }
                }
                StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => {
                    self.check_pii_egress(subject, branch, params, body, internal_gidx);
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.check_pii_egress(subject, branch, params, then_body, internal_gidx);
                    self.check_pii_egress(subject, branch, params, else_body, internal_gidx);
                }
                _ => {}
            }
        }
    }

    fn find_pii_in_expr(&self, e: &Expr, params: &[ParamDecl]) -> Option<(String, String)> {
        match &e.kind {
            ExprKind::Field {
                target,
                field,
                res_idx,
                ..
            } => {
                if let Some(ridx) = res_idx {
                    let r = &self.spec.resources[*ridx];
                    if r.fields.iter().any(|f| &f.name == field && f.is_pii) {
                        return Some((r.name.clone(), field.clone()));
                    }
                }
                self.find_pii_in_expr(target, params)
            }
            ExprKind::Unary { operand, .. } => self.find_pii_in_expr(operand, params),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.find_pii_in_expr(lhs, params).or_else(|| self.find_pii_in_expr(rhs, params))
            }
            _ => None,
        }
    }

    /// Evaluates in i128 (each term fits) and saturates, so displaying a model never overflows.
    fn eval_model_lin(m: &Model, lin: &LinExpr) -> i64 {
        let mut sum = lin.constant as i128;
        for &(v, c) in &lin.terms {
            sum = sum.saturating_add(c as i128 * m.ints[v] as i128);
        }
        sum.clamp(i64::MIN as i128, i64::MAX as i128) as i64
    }

    fn eval_model_bool(m: &Model, b: &BoolExpr) -> bool {
        match b {
            BoolExpr::True => true,
            BoolExpr::False => false,
            BoolExpr::Var(v) => m.bools[*v],
            BoolExpr::LeZero(lin) => Self::eval_model_lin(m, lin) <= 0,
            BoolExpr::Not(inner) => !Self::eval_model_bool(m, inner),
            BoolExpr::And(items) => items.iter().all(|e| Self::eval_model_bool(m, e)),
            BoolExpr::Or(items) => items.iter().any(|e| Self::eval_model_bool(m, e)),
        }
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

    /// The solver could neither prove nor refute a check (search budget exhausted or integer
    /// overflow). Reported as a finding so an undecided spec never verifies cleanly.
    fn report_inconclusive(&mut self, subject: &str, branch: Option<&str>, loc: SrcLoc, check: &str) {
        self.report(
            "INCONCLUSIVE",
            subject,
            branch,
            loc,
            &format!(
                "The SMT solver could not decide the {} check (search budget exhausted or integer arithmetic overflow); the result is unknown, not proven.",
                check
            ),
            None,
        );
    }

    fn report(
        &mut self,
        kind: &str,
        subject: &str,
        branch: Option<&str>,
        loc: SrcLoc,
        message: &str,
        counterexample_json: Option<String>,
    ) {
        self.finding_count += 1;
        if self.collect_only {
            self.collected.push(VerifyFinding {
                kind: kind.to_string(),
                subject: subject.to_string(),
                branch: branch.map(|s| s.to_string()),
                rule: None,
                _line: loc.line,
                _col: loc.col,
                message: message.to_string(),
                counterexample_json,
            });
            return;
        }

        if self.opts.json_mode {
            if !self.json_first {
                println!(",");
            }
            self.json_first = false;
            print!("  {{\"kind\":{},\"subject\":{},\"line\":{},\"col\":{},\"message\":{}",
                json_escape_str(kind),
                json_escape_str(subject),
                loc.line,
                loc.col,
                json_escape_str(message)
            );
            if let Some(cx) = counterexample_json {
                print!(",\"counterexample\":{}", cx);
            }
            print!("}}");
            return;
        }

        println!("[{}] {}:{}:{} ({})", kind, self.filename, loc.line, loc.col, subject);
        println!("  {}", message);
        if let Some(cx) = counterexample_json {
            println!("  Counterexample: {}", cx);
        }
        println!();
    }
}

fn dfs_cycle(
    u: usize,
    adj: &[Vec<usize>],
    color: &mut [u8],
    stack: &mut Vec<usize>,
) -> Option<Vec<usize>> {
    color[u] = 1;
    stack.push(u);
    for &v in &adj[u] {
        if color[v] == 1 {
            let pos = stack.iter().position(|&x| x == v).unwrap_or(0);
            let mut cyc = stack[pos..].to_vec();
            cyc.push(v);
            return Some(cyc);
        }
        if color[v] == 0 {
            if let Some(cyc) = dfs_cycle(v, adj, color, stack) {
                return Some(cyc);
            }
        }
    }
    stack.pop();
    color[u] = 2;
    None
}

pub fn json_escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            // JSON forbids every raw control character, not just the common ones.
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn json_escape_print(s: &str) {
    print!("{}", json_escape_str(s));
}
