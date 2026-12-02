use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, Model, Solver};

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
        if self.solver.check_sat().is_none() {
            self.report(
                "RULE_CONTRADICTION",
                "Rules",
                None,
                SrcLoc { line: 1, col: 1 },
                "Global rules are mutually contradictory: no valid non-empty state exists.",
                None,
            );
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
                            Val::Int(ri.scale(li.constant))
                        } else if ri.terms.is_empty() {
                            Val::Int(li.scale(ri.constant))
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
            if !self.check_action_permitted_for(action_idx, LinExpr::var(actor_v)) {
                self.report(
                    "DEAD_PERMISSION",
                    &act.name,
                    None,
                    act.loc,
                    "No actor can ever satisfy the permissions for this action under current rules.",
                    None,
                );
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
                let allowed = self.check_action_permitted_for(callee_idx, LinExpr::constant(caller_slot));
                self.solver.pop();
                if !allowed {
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

    fn check_action_permitted_for(&mut self, action_idx: usize, actor_expr: LinExpr) -> bool {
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
        self.solver.check_sat().is_some()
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
            if let Some(m) = self.solver.check_sat() {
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
                let allowed = self.check_action_permitted_for(callee_idx, LinExpr::constant(caller_slot));
                self.solver.pop();
                if !allowed {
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
        for w in &all_writes {
            if w.is_rmw && !w.locked {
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
                StmtKind::Call { callee, args } | StmtKind::LetCall { callee, args, .. } => {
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
                StmtKind::Spawn { event_name, args } => {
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
                    let res_name = params
                        .iter()
                        .find(|p| p._name == *target_name)
                        .and_then(|p| match &p.ty {
                            ValueType::Resource { name, .. } => Some(name.clone()),
                            _ => None,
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
                StmtKind::Return { .. } => {}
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
            if let Some(m) = s.check_sat() {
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
                            Some(r.scale(l.constant))
                        } else if r.terms.is_empty() {
                            Some(l.scale(r.constant))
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

    fn eval_model_lin(m: &Model, lin: &LinExpr) -> i64 {
        let mut sum = lin.constant;
        for &(v, c) in &lin.terms {
            sum += c * m.ints[v];
        }
        sum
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
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn json_escape_print(s: &str) {
    print!("{}", json_escape_str(s));
}
