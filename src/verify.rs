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

        // 1. Must declare `on Ok` (accepted outcome).
        if !act.branches.iter().any(|b| b.category == ErrorCategory::Ok) {
            self.report(
                "UNHANDLED_EDGE_CASE",
                &act.name,
                None,
                act.loc,
                "Action has no `on Ok` (accepted) outcome.",
                Some("{\"missing\":\"Ok\"}".to_string()),
            );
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
