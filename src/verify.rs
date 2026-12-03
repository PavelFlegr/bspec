use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, Model, SatResult, Solver};

mod flow_checks;
mod symexec;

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
    /// Where the finding is anchored; `loc.file` indexes `Spec::source_files`.
    pub loc: SrcLoc,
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
    opts: VerifyOptions,
    actor_count: usize,
    solver: Solver,

    pre: Vec<ResVars>,
    actor_in_group: Vec<Vec<usize>>,
    rel_holds: Vec<Vec<Vec<usize>>>,

    /// Set when a non-linear product had to be approximated by an unknown value.
    nonlinear_seen: std::cell::Cell<bool>,
    /// Some liveness transition query came back Unknown (edge kept, result not proven).
    liveness_undecided: std::cell::Cell<bool>,
    collected: Vec<VerifyFinding>,
    /// Checks stop being started once this passes (see `verify_spec_collect_until`).
    deadline: Option<std::time::Instant>,
    stopped_at_deadline: bool,
}

/// Verifies a resolved, sema-checked spec and returns its findings. Printing them (text or
/// JSON, deduplicated across layer views) is the caller's job; each finding carries its
/// source location, so `_filename` is not needed to place it.
pub fn verify_spec_collect(_filename: &str, spec: &Spec, mut opts: VerifyOptions) -> Vec<VerifyFinding> {
    opts.scope = opts.scope.clamp(2, 8);
    let mut v = Verifier::new(spec, opts);
    v.run();
    v.collected
}

/// `verify_spec_collect` with a time budget, for callers that must stay responsive (the web
/// studio). No new check starts after `deadline`; a check already running is not
/// interrupted. Returns the findings so far and whether every check ran.
pub fn verify_spec_collect_until(spec: &Spec, mut opts: VerifyOptions, deadline: std::time::Instant) -> (Vec<VerifyFinding>, bool) {
    opts.scope = opts.scope.clamp(2, 8);
    let mut v = Verifier::new(spec, opts);
    v.deadline = Some(deadline);
    v.run();
    (v.collected, !v.stopped_at_deadline)
}

impl<'a> Verifier<'a> {
    fn new(spec: &'a Spec, opts: VerifyOptions) -> Self {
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
            opts,
            actor_count,
            solver,
            pre,
            actor_in_group,
            rel_holds,
            nonlinear_seen: std::cell::Cell::new(false),
            liveness_undecided: std::cell::Cell::new(false),
            collected: Vec::new(),
            deadline: None,
            stopped_at_deadline: false,
        }
    }

    fn out_of_time(&mut self) -> bool {
        if self.deadline.is_some_and(|d| std::time::Instant::now() >= d) {
            self.stopped_at_deadline = true;
        }
        self.stopped_at_deadline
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

    fn run(&mut self) {
        // Check 1: Rule satisfiability (a valid non-empty state exists). Checked before the
        // rules become global assumptions, so a contradiction can be traced to a rule.
        let rule_exprs: Vec<BoolExpr> = (0..self.spec.rules.len()).map(|i| self.eval_rule(i)).collect();
        self.check_rules_satisfiable(&rule_exprs);
        for rule_expr in rule_exprs {
            self.solver.assert(rule_expr);
        }

        // Check 2: Actions (required faults, Ok outcome, permission satisfiability, cross-system calls).
        for a in 0..self.spec.actions.len() {
            if self.out_of_time() {
                return;
            }
            self.verify_action(a);
        }
        if self.out_of_time() {
            return;
        }
        self.verify_action_call_cycles();

        // Check 3: Events (state exhaustiveness + event spawn cycle detection).
        for e in 0..self.spec.events.len() {
            if self.out_of_time() {
                return;
            }
            self.verify_event(e);
        }
        if self.out_of_time() {
            return;
        }
        self.verify_event_spawn_cycles();

        // Check 4: Idempotency & Race Conditions (tx boundaries, locks, SMT double-execution).
        if self.out_of_time() {
            return;
        }
        self.verify_idempotency_and_races();

        // Check 5: Unbounded Inductive Invariant Preservation (∀N Skolemized QF_LIA proof).
        if self.out_of_time() {
            return;
        }
        self.verify_inductive_invariants();

        // Check 6: Multi-Step Concurrent Interleavings (TOCTOU) & TLA+-style Liveness (~>).
        if self.out_of_time() {
            return;
        }
        self.verify_interleavings_and_liveness();

        // Check 7: Column Indexing & Slow-Read Detection (B-tree leftmost-prefix matching).
        if self.out_of_time() {
            return;
        }
        self.verify_indexes_and_reads();

        // Check 8: Production Reliability (lock-order deadlocks, dual-write outbox, dangling refs, callee faults).
        if self.out_of_time() {
            return;
        }
        self.verify_reliability_checks();

        // Check 9: Operational Reliability (timeout budgets, retry amplification, N+1 loops).
        if self.out_of_time() {
            return;
        }
        self.verify_operational_checks();

        // Check 10: Security, Saga Compensation, Dead Branches & PII Egress.
        if self.out_of_time() {
            return;
        }
        self.verify_advanced_checks();

        if self.liveness_undecided.get() {
            self.report_inconclusive("Liveness", None, SrcLoc { line: 1, col: 1, file: 0 }, "liveness transition");
        }
        if self.nonlinear_seen.get() {
            self.report(
                "INCONCLUSIVE",
                "Rules",
                None,
                SrcLoc { line: 1, col: 1, file: 0 },
                "Non-linear multiplication (variable * variable) is outside QF_LIA; its value was treated as unknown, so results involving it are approximate.",
                None,
            );
        }
    }

    /// Checks that the rules admit a state with at least one row of every resource. On a
    /// contradiction, reports it at the first rule that cannot hold together with the rules
    /// declared before it (re-checking growing prefixes; only done when the rules conflict).
    fn check_rules_satisfiable(&mut self, rule_exprs: &[BoolExpr]) {
        let first_rule_loc = self.spec.rules.first().map_or(SrcLoc { line: 1, col: 1, file: 0 }, |r| r.loc);
        self.solver.push();
        for r in 0..self.spec.resources.len() {
            let ex = self.pre[r].exists[0].clone();
            self.solver.assert(ex);
        }
        self.solver.push();
        for rule_expr in rule_exprs {
            self.solver.assert(rule_expr.clone());
        }
        let result = self.solver.check_sat();
        self.solver.pop();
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
                // Actor arguments range over all actor slots (generic + systems), rows over `scope`.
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

    /// Can `actor_expr` pass some permission of the action for some arguments? Resource
    /// arguments of one type may be distinct rows or the same row, so every aliasing is tried.
    fn check_action_permitted_for(&mut self, action_idx: usize, actor_expr: LinExpr) -> SatResult {
        let params = self.spec.actions[action_idx].params.clone();
        let relevant = self.params_mentioned_by_permissions(action_idx, params.len());
        let Some(assignments) = self.param_row_assignments(&params, &relevant) else {
            return SatResult::Unknown;
        };
        let mut outcome = SatResult::Unsat;
        for rows in assignments {
            match self.check_action_permitted_with_rows(action_idx, &actor_expr, &params, &rows) {
                SatResult::Sat(m) => return SatResult::Sat(m),
                SatResult::Unknown => outcome = SatResult::Unknown,
                SatResult::Unsat => {}
            }
        }
        outcome
    }

    /// `mentioned[k]`: some permission of the action refers to argument `k`.
    fn params_mentioned_by_permissions(&self, action_idx: usize, param_count: usize) -> Vec<bool> {
        (0..param_count)
            .map(|k| {
                self.spec.permissions.iter().filter(|p| p.action_idx == Some(action_idx)).any(|perm| {
                    perm.param_names.get(k + 1).is_some_and(|name| Self::expr_mentions_ident(&perm.body, name))
                })
            })
            .collect()
    }

    /// Row choices for every resource argument (`rows[k]`, unused for other types): the
    /// cartesian product of each resource type's aliasings (see `row_aliasings`) over the
    /// `relevant` arguments. Each choice costs an SMT query, so only arguments a query
    /// constrains need distinguishing: the others sit on row 0 of their type, which is either
    /// the first relevant argument's row or a row the argument needs anyway, so it adds no
    /// constraint. `None` when more than `MAX_ROW_ASSIGNMENTS` choices remain; callers
    /// report the check as inconclusive rather than hang.
    fn param_row_assignments(&self, params: &[ParamDecl], relevant: &[bool]) -> Option<Vec<Vec<usize>>> {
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
        actor_expr: &LinExpr,
        params: &[ParamDecl],
        rows: &[usize],
    ) -> SatResult {
        self.solver.push();
        let mut param_vals = Vec::with_capacity(params.len());
        for (k, p) in params.iter().enumerate() {
            match p.ty {
                ValueType::Bool => param_vals.push(Val::Bool(BoolExpr::Var(self.solver.fresh_bool()))),
                ValueType::Actor => {
                    // Any actor (generic or system) may be passed, not just slot 0.
                    let v = self.solver.fresh_int();
                    Self::assert_domain(&mut self.solver, v, self.actor_count);
                    param_vals.push(Val::Int(LinExpr::var(v)));
                }
                ValueType::Resource { res_idx: Some(ridx), .. } => {
                    let ex = self.pre[ridx].exists[rows[k]].clone();
                    self.solver.assert(ex);
                    param_vals.push(Val::Int(LinExpr::constant(rows[k] as i64)));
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
        let result = self.solver.check_sat();
        self.solver.pop();
        result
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
        let Some((_, ridx)) = Self::event_primary_param(ev) else {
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

    /// The resource parameter an event dispatches on: its `on <State>` handlers name states of
    /// this parameter. Every check must use this one definition.
    fn event_primary_param(ev: &EventDecl) -> Option<(String, usize)> {
        ev.params.iter().find_map(|p| match p.ty {
            ValueType::Resource { res_idx: Some(r), .. } => Some((p._name.clone(), r)),
            _ => None,
        })
    }

    /// Reports a cycle in the spawn/call graph over events and actions that contains at least
    /// one `spawn`: an event that (directly, or through the actions it calls) spawns itself
    /// again loops forever. Cycles made only of calls are action call cycles, which
    /// `verify_action_call_cycles` reports as ACTION_CALL_CYCLE (events cannot be called).
    fn verify_event_spawn_cycles(&mut self) {
        let graph = self.spawn_call_graph();
        let Some(cycle) = graph.spawn_edges.iter().find_map(|&(from, to)| {
            // A spawn edge closes a cycle when its source is reachable again from its target.
            graph_path(&graph.adj, to, from).map(|mut path| {
                path.push(to);
                path
            })
        }) else {
            return;
        };
        let names: Vec<&str> = cycle.iter().map(|&node| graph.node_names[node].as_str()).collect();
        let path = names.join(" -> ");
        // The cycle starts at a spawned event (`to` of the closing spawn edge).
        let ev = &self.spec.events[cycle[0]];
        self.report(
            "EVENT_SPAWN_CYCLE",
            &ev.name,
            None,
            ev.loc,
            &format!("Cyclic event spawning detected: {}", path),
            Some(format!("{{\"cycle\":{}}}", json_escape_str(&path))),
        );
    }

    /// Nodes `0..events.len()` are events, the rest actions (offset by the event count).
    /// Edges are `spawn E` (to an event) and `call A` (to an action) from every handler/branch.
    fn spawn_call_graph(&self) -> SpawnCallGraph {
        let n_events = self.spec.events.len();
        let event_node = |name: &str| self.spec.events.iter().position(|e| e.name == name);
        let action_node = |name: &str| self.spec.actions.iter().position(|a| a.name == name).map(|i| n_events + i);
        let mut graph = SpawnCallGraph {
            adj: vec![Vec::new(); n_events + self.spec.actions.len()],
            spawn_edges: Vec::new(),
            node_names: self.spec.events.iter().map(|e| e.name.clone()).chain(self.spec.actions.iter().map(|a| a.name.clone())).collect(),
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
                        let flow = symexec::Flow {
                            subject: act_name.clone(),
                            branch: br_label.clone(),
                            params: params.clone(),
                            entry_state: None,
                            body: br.body.clone(),
                        };
                        self.check_flow_idempotency(&flow);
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
            let primary_var = Self::event_primary_param(ev).map(|(name, _)| name).unwrap_or_default();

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
                            let flow = Self::event_handler_flow(&self.spec.events[eidx], h);
                            self.check_flow_idempotency(&flow);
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
        let mut found = false;
        walk_stmts(stmts, &mut |st| {
            if matches!(&st.kind, StmtKind::Tx { locks, .. } if !locks.is_empty()) {
                found = true;
            }
        });
        found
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
            ExprKind::InGroup { actor, .. } => Self::expr_mentions_ident(actor, target),
            ExprKind::Quant { var_name, body, .. } => var_name != target && Self::expr_mentions_ident(body, target),
            ExprKind::IntLit(_) | ExprKind::BoolLit(_) => false,
        }
    }

    /// The longest sequence of transactions one execution can commit.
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
                StmtKind::ForQuery { body, .. } => {
                    // A loop body runs once per row, so its transactions repeat.
                    let once = Self::max_sequential_txs(body);
                    seq.extend(once.iter().map(|t| format!("{} (row 1)", t)));
                    seq.extend(once.iter().map(|t| format!("{} (row 2)", t)));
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

    /// The state `primary_var` is unconditionally left in when the handler finishes: the last
    /// `primary_var.state = X` on the handler's straight-line path (top level or inside `tx`).
    /// Transitions under `if` / `for` may not run, and an early `return` in a branch may skip
    /// a later transition, so neither counts.
    fn find_state_transition(stmts: &[Stmt], primary_var: &str) -> Option<String> {
        if Self::has_conditional_return(stmts) {
            return None;
        }
        let mut found = None;
        for st in stmts {
            match &st.kind {
                StmtKind::Assign { target_name, field_name, value } if target_name == primary_var && field_name == "state" => {
                    found = match &value.kind {
                        ExprKind::Ident { name, .. } => Some(name.clone()),
                        _ => None,
                    };
                }
                StmtKind::Tx { body, .. } => {
                    if let Some(inner) = Self::find_state_transition(body, primary_var) {
                        found = Some(inner);
                    } else if Self::assigns_state_anywhere(body, primary_var) {
                        found = None;
                    }
                }
                StmtKind::If { .. } | StmtKind::ForQuery { .. } => {
                    // A conditional transition after the unconditional one may leave another state.
                    if Self::assigns_state_anywhere(std::slice::from_ref(st), primary_var) {
                        found = None;
                    }
                }
                _ => {}
            }
        }
        found
    }

    fn has_conditional_return(stmts: &[Stmt]) -> bool {
        let mut found = false;
        walk_stmts(stmts, &mut |st| {
            if let StmtKind::If { .. } | StmtKind::ForQuery { .. } = st.kind {
                walk_stmts(std::slice::from_ref(st), &mut |inner| {
                    found |= matches!(inner.kind, StmtKind::Return { .. })
                });
            }
        });
        found
    }

    fn assigns_state_anywhere(stmts: &[Stmt], var: &str) -> bool {
        let mut assigns = false;
        walk_stmts(stmts, &mut |st| {
            assigns |= matches!(&st.kind, StmtKind::Assign { target_name, field_name, .. } if target_name == var && field_name == "state")
        });
        assigns
    }

    /* ---- Check 6: Multi-Step Concurrent Interleavings (TOCTOU) & Liveness (~>) ---- */

    fn verify_interleavings_and_liveness(&mut self) {
        // 6a. Collect all state-mutating / deleting flows per resource type
        /// One action branch or event handler body.
        struct Flow {
            label: String,
            params: Vec<ParamDecl>,
            body: Vec<Stmt>,
            /// The event's primary parameter: handler dispatch (`on Active { ... }`) is itself
            /// a state check made before the body runs.
            dispatch_var: Option<String>,
        }
        let mut res_mutators: Vec<(usize, String, String)> = Vec::new(); // (ridx, flow_name, effect_desc)
        let mut flows: Vec<Flow> = Vec::new();
        for act in &self.spec.actions {
            for br in act.branches.iter().filter(|b| !b.body.is_empty()) {
                flows.push(Flow {
                    label: format!("{} :: on {}", act.name, br.category.as_str()),
                    params: act.params.clone(),
                    body: br.body.clone(),
                    dispatch_var: None,
                });
            }
        }
        for ev in &self.spec.events {
            let dispatch_var = Self::event_primary_param(ev).map(|(name, _)| name);
            for h in ev.handlers.iter().filter(|h| !h.body.is_empty()) {
                flows.push(Flow {
                    label: format!("{} :: on {}", ev.name, h.state_name),
                    params: ev.params.clone(),
                    body: h.body.clone(),
                    dispatch_var: dispatch_var.clone(),
                });
            }
        }
        for Flow { label, params, body, .. } in &flows {
            let mut effects = Vec::new();
            self.collect_state_effects(params, body, &mut effects);
            for (ridx, new_state) in effects {
                let effect = match new_state {
                    Some(st) => format!("sets state = {}", self.spec.resources[ridx].states[st]),
                    None => "deletes resource".to_string(),
                };
                res_mutators.push((ridx, label.clone(), effect));
            }
        }
        let transition_edges = self.liveness_transition_edges();

        // 6b. Multi-step TOCTOU Interleaving check:
        // If Flow A checks/assumes `p.state` BEFORE a remote `call` yield point, and then mutates `p`
        // AFTER the yield point without re-checking `p.state` inside the post-yield `tx`,
        // AND some Flow B can mutate/delete resource `R` during the yield -> TOCTOU_INTERLEAVING_BUG!
        for Flow { label, params, body, dispatch_var } in &flows {
            let (subject, branch) = label.split_once(" :: ").unwrap_or((label.as_str(), ""));
            let row_vars = self.row_var_bindings(params, body);
            let mut stale = Vec::new();
            let mut scan = YieldScan { checked: dispatch_var.iter().cloned().collect(), yield_call: None };
            Self::scan_stale_state_checks(body, &mut scan, &mut stale);
            for (mv, ycallee, loc) in stale {
                let Some(&(_, ridx)) = row_vars.iter().find(|(v, _)| *v == mv) else {
                    continue;
                };
                let rname = &self.spec.resources[ridx].name;
                let Some((_, other_flow, eff)) = res_mutators.iter().find(|(rr, _, _)| *rr == ridx) else {
                    continue;
                };
                self.report(
                    "TOCTOU_INTERLEAVING_BUG",
                    subject,
                    Some(branch),
                    loc,
                    &format!(
                        "Stale state check on '{}' ({}) across remote call '{}': '{}' can interleave ({}) before this `tx` runs. Re-check '{}.state' inside the `tx`.",
                        mv, rname, ycallee, other_flow, eff, mv
                    ),
                    Some(format!(
                        "{{\"resource\":{},\"trace\":[\"1. {} checks {}.state\",\"2. {} yields at call {}\",\"3. {} interleaves ({})\",\"4. {} mutates {} under stale state\"]}}",
                        json_escape_str(rname),
                        subject, mv,
                        subject, ycallee,
                        other_flow, eff,
                        subject, mv
                    )),
                );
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

    /// `(ridx, Some(new_state))` for every `row.state = State` and `(ridx, None)` for every
    /// `delete`, anywhere in the body. Rows bound by loops, queries, creates, upserts and call
    /// results count as much as parameters: any of them can be the row another flow checked.
    fn collect_state_effects(&self, params: &[ParamDecl], stmts: &[Stmt], out: &mut Vec<(usize, Option<usize>)>) {
        let row_vars = self.row_var_bindings(params, stmts);
        let row_res = |name: &str| row_vars.iter().rev().find(|(v, _)| v == name).map(|&(_, ridx)| ridx);
        walk_stmts(stmts, &mut |st| match &st.kind {
            StmtKind::Assign { target_name, field_name, value } if field_name == "state" => {
                if let (Some(ridx), ExprKind::Ident { state_val_idx: Some(to_st), .. }) =
                    (row_res(target_name), &value.kind)
                {
                    out.push((ridx, Some(*to_st)));
                }
            }
            StmtKind::Delete { target_name, by_key: None } => {
                if let Some(ridx) = row_res(target_name) {
                    out.push((ridx, None));
                }
            }
            // `delete Res by(key)` names the resource type itself.
            StmtKind::Delete { target_name, by_key: Some(_) } => {
                if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *target_name) {
                    out.push((ridx, None));
                }
            }
            _ => {}
        });
    }

    /// `(variable, resource)` for every row variable of a flow: resource parameters plus rows
    /// bound anywhere in the body (`for x in query`, `let x = query/create/upsert`, and
    /// `let x = call F(...)` when F returns a resource). Flat rather than scoped: a shadowed
    /// name resolves to its latest binding, which is good enough for these syntactic checks.
    fn row_var_bindings(&self, params: &[ParamDecl], stmts: &[Stmt]) -> Vec<(String, usize)> {
        let resource_named = |name: &str| self.spec.resources.iter().position(|r| r.name == name);
        let mut bindings: Vec<(String, usize)> = params
            .iter()
            .filter_map(|p| match p.ty {
                ValueType::Resource { res_idx: Some(ridx), .. } => Some((p._name.clone(), ridx)),
                _ => None,
            })
            .collect();
        walk_stmts(stmts, &mut |st| {
            let bound = match &st.kind {
                StmtKind::ForQuery { var_name, res_name, .. }
                | StmtKind::Query { var_name: Some(var_name), res_name, .. }
                | StmtKind::Create { var_name: Some(var_name), res_name, .. }
                | StmtKind::Upsert { var_name: Some(var_name), res_name, .. } => {
                    resource_named(res_name).map(|ridx| (var_name.clone(), ridx))
                }
                StmtKind::LetCall { var_name, callee, .. } => {
                    let callee_returns = self.spec.actions.iter().find(|a| a.name == *callee).and_then(|a| a.return_type.as_ref());
                    match callee_returns {
                        Some(ValueType::Resource { res_idx: Some(ridx), .. }) => Some((var_name.clone(), *ridx)),
                        _ => None,
                    }
                }
                _ => None,
            };
            bindings.extend(bound);
        });
        bindings
    }

    /// Finds `(var, yield_callee, loc)` where `var.state` was checked (`assume` / `if`) before a
    /// remote call and `var` is then mutated in a later `tx` that does not re-check it.
    fn scan_stale_state_checks(stmts: &[Stmt], scan: &mut YieldScan, out: &mut Vec<(String, String, SrcLoc)>) {
        for st in stmts {
            match &st.kind {
                StmtKind::Assume { cond } => {
                    if scan.yield_call.is_none() {
                        Self::collect_checked_state_vars(cond, &mut scan.checked);
                    }
                }
                StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                    if scan.yield_call.is_none() {
                        scan.yield_call = Some(callee.clone());
                    }
                }
                StmtKind::If { cond, then_body, else_body } => {
                    if scan.yield_call.is_none() {
                        Self::collect_checked_state_vars(cond, &mut scan.checked);
                    }
                    let mut then_scan = scan.clone();
                    Self::scan_stale_state_checks(then_body, &mut then_scan, out);
                    let mut else_scan = scan.clone();
                    Self::scan_stale_state_checks(else_body, &mut else_scan, out);
                    // After the `if`, either arm may have run.
                    for v in then_scan.checked.into_iter().chain(else_scan.checked) {
                        if !scan.checked.contains(&v) {
                            scan.checked.push(v);
                        }
                    }
                    scan.yield_call = scan.yield_call.take().or(then_scan.yield_call).or(else_scan.yield_call);
                }
                StmtKind::Tx { body, .. } => match scan.yield_call.clone() {
                    Some(callee) => {
                        let mut rechecked = Vec::new();
                        let mut mutated: Vec<(String, SrcLoc)> = Vec::new();
                        walk_stmts(body, &mut |inner| match &inner.kind {
                            StmtKind::Assume { cond } | StmtKind::If { cond, .. } => {
                                Self::collect_checked_state_vars(cond, &mut rechecked)
                            }
                            StmtKind::Assign { target_name, .. } | StmtKind::Delete { target_name, by_key: None } => {
                                mutated.push((target_name.clone(), inner.loc))
                            }
                            _ => {}
                        });
                        for (var, loc) in mutated {
                            if scan.checked.contains(&var) && !rechecked.contains(&var) {
                                out.push((var, callee.clone(), loc));
                            }
                        }
                    }
                    None => Self::scan_stale_state_checks(body, scan, out),
                },
                StmtKind::ForQuery { body, .. } => Self::scan_stale_state_checks(body, scan, out),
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
        let mut locks = LockGraph {
            adj: vec![Vec::new(); n_res],
            edge_flows: Vec::new(),
            same_type_nested: Vec::new(),
        };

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
            let mut call_stack = vec![subject.clone()];
            self.collect_lock_edges(&flow_label, params, &mut local_res, body, &[], &mut call_stack, &mut locks);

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
            if let Some(cyc) = dfs_cycle(start, &locks.adj, &mut color, &mut stack) {
                let names: Vec<&str> = cyc
                    .iter()
                    .map(|&i| self.spec.resources[i].name.as_str())
                    .collect();
                let path = names.join(" -> ");
                let mut flows_involved: Vec<String> = Vec::new();
                let mut rep_loc = self.spec.resources[cyc[0]].loc;
                for w in cyc.windows(2) {
                    if let Some((_, _, fl, loc)) =
                        locks.edge_flows.iter().find(|(u, v, _, _)| *u == w[0] && *v == w[1])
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

        // Two rows of one resource type locked one after the other in caller-chosen order:
        // concurrent calls with swapped arguments (`f(x, y)` / `f(y, x)`) lock them ABBA.
        let mut reported_types: Vec<usize> = Vec::new();
        for (ridx, _, loc) in &locks.same_type_nested {
            if reported_types.contains(ridx) {
                continue;
            }
            reported_types.push(*ridx);
            let res_name = self.spec.resources[*ridx].name.clone();
            let mut flows: Vec<String> = Vec::new();
            for (r, fl, _) in &locks.same_type_nested {
                if r == ridx && !flows.contains(fl) {
                    flows.push(fl.clone());
                }
            }
            self.report(
                "LOCK_ORDER_DEADLOCK",
                "Transactions",
                None,
                *loc,
                &format!(
                    "Potential deadlock: flows [{}] lock one '{}' row while holding another, in argument order. Concurrent calls with swapped rows acquire them in opposite order; lock both rows in one `locks(a, b)` (acquired in key order) instead.",
                    flows.join(", "),
                    res_name
                ),
                Some(format!(
                    "{{\"cycle\":{},\"flows\":[{}]}}",
                    json_escape_str(&format!("{} -> {}", res_name, res_name)),
                    flows.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(",")
                )),
            );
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

            // Callees whose faults propagate: every non-best-effort body call, plus header
            // `calls X` that the body never makes (header-only callees have no call site that
            // could mark them best-effort). `act.calls` also lists body callees, hence the filter.
            let mut strict_calls: Vec<String> = Vec::new();
            let mut body_callees: Vec<String> = Vec::new();
            for br in &self.spec.actions[aidx].branches {
                Self::collect_body_callees(&br.body, &mut strict_calls, &mut body_callees);
            }
            for callee in act_calls {
                if !body_callees.contains(&callee) && !strict_calls.contains(&callee) {
                    strict_calls.push(callee);
                }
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

    /// Adds every callee of the body to `all` and the non-best-effort ones to `strict`.
    fn collect_body_callees(stmts: &[Stmt], strict: &mut Vec<String>, all: &mut Vec<String>) {
        walk_stmts(stmts, &mut |st| {
            if let StmtKind::Call { callee, best_effort, .. } | StmtKind::LetCall { callee, best_effort, .. } = &st.kind {
                if !all.contains(callee) {
                    all.push(callee.clone());
                }
                if !*best_effort && !strict.contains(callee) {
                    strict.push(callee.clone());
                }
            }
        });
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

    /// `outer_locks` holds `(resource, lock variable)` for every row locked by enclosing `tx`s.
    /// `call_stack` lists the flow and the actions being followed through calls (cycle guard).
    #[allow(clippy::too_many_arguments)]
    fn collect_lock_edges(
        &self,
        flow_label: &str,
        params: &[ParamDecl],
        local_res: &mut Vec<(String, usize)>,
        stmts: &[Stmt],
        outer_locks: &[(usize, String)],
        call_stack: &mut Vec<String>,
        graph: &mut LockGraph,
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
                        let Some(ridx) = self.resolve_lock_res_idx(l, params, local_res) else { continue };
                        for (prev, prev_var) in outer_locks {
                            // Rows of one type listed in a single `locks(...)` are acquired in key
                            // order; only a row taken while an enclosing tx holds another is unordered.
                            if *prev == ridx && prev_var != l {
                                graph.same_type_nested.push((ridx, flow_label.to_string(), st.loc));
                            }
                        }
                        for (prev, _) in &cur_held {
                            if *prev != ridx && !graph.adj[*prev].contains(&ridx) {
                                graph.adj[*prev].push(ridx);
                                graph.edge_flows.push((*prev, ridx, flow_label.to_string(), st.loc));
                            }
                        }
                        if !cur_held.iter().any(|(_, v)| v == l) {
                            cur_held.push((ridx, l.clone()));
                        }
                    }
                    self.collect_lock_edges(flow_label, params, local_res, body, &cur_held, call_stack, graph);
                }
                StmtKind::If { then_body, else_body, .. } => {
                    self.collect_lock_edges(flow_label, params, local_res, then_body, outer_locks, call_stack, graph);
                    self.collect_lock_edges(flow_label, params, local_res, else_body, outer_locks, call_stack, graph);
                }
                StmtKind::ForQuery { var_name, res_name, body, .. } => {
                    let saved = local_res.len();
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        local_res.push((var_name.clone(), ridx));
                    }
                    self.collect_lock_edges(flow_label, params, local_res, body, outer_locks, call_stack, graph);
                    local_res.truncate(saved);
                }
                StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } if !outer_locks.is_empty() => {
                    self.collect_callee_lock_edges(flow_label, callee, args, outer_locks, call_stack, graph);
                }
                _ => {}
            }
        }
    }

    /// A call made inside a `tx` keeps the caller's row locks held while the callee runs, so
    /// every lock the callee (transitively) takes is ordered after them. Held rows passed as
    /// arguments are renamed to the callee's parameter (re-locking the same row is no
    /// conflict); the others get names no callee variable can have.
    fn collect_callee_lock_edges(
        &self,
        flow_label: &str,
        callee: &str,
        args: &[Expr],
        held: &[(usize, String)],
        call_stack: &mut Vec<String>,
        graph: &mut LockGraph,
    ) {
        let Some(callee_act) = self.spec.actions.iter().find(|a| a.name == callee) else { return };
        if call_stack.iter().any(|c| c == callee) {
            return; // Call cycle: reported as ACTION_CALL_CYCLE; its locks were already followed.
        }
        let held_in_callee: Vec<(usize, String)> = held
            .iter()
            .map(|(ridx, var)| {
                let passed_as = args.iter().zip(&callee_act.params).find_map(|(arg, param)| match &arg.kind {
                    ExprKind::Ident { name, .. } if name == var => Some(param._name.clone()),
                    _ => None,
                });
                (*ridx, passed_as.unwrap_or_else(|| format!("{}::{}", call_stack.len(), var)))
            })
            .collect();
        let callee_label = format!("{} -> {}", flow_label, callee);
        call_stack.push(callee.to_string());
        for br in callee_act.branches.iter().filter(|b| !b.body.is_empty()) {
            let mut callee_locals = Vec::new();
            self.collect_lock_edges(&callee_label, &callee_act.params, &mut callee_locals, &br.body, &held_in_callee, call_stack, graph);
        }
        call_stack.pop();
    }

    /// Whether some assignment, create, upsert or delete runs inside a `tx`.
    fn stmts_have_tx_write(stmts: &[Stmt]) -> bool {
        let is_write = |st: &Stmt| {
            matches!(
                st.kind,
                StmtKind::Assign { .. } | StmtKind::Create { .. } | StmtKind::Upsert { .. } | StmtKind::Delete { .. }
            )
        };
        let mut found = false;
        walk_stmts(stmts, &mut |st| {
            if let StmtKind::Tx { body, .. } = &st.kind {
                walk_stmts(body, &mut |inner| found |= is_write(inner));
            }
        });
        found
    }

    fn collect_spawns_outside_tx(stmts: &[Stmt], in_tx: bool, out: &mut Vec<(String, SrcLoc)>) {
        for st in stmts {
            match &st.kind {
                StmtKind::Spawn { event_name, .. } if !in_tx => out.push((event_name.clone(), st.loc)),
                StmtKind::Tx { body, .. } => Self::collect_spawns_outside_tx(body, true, out),
                _ => {
                    for block in nested_blocks(st) {
                        Self::collect_spawns_outside_tx(block, in_tx, out);
                    }
                }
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
                    let mut deleted_in_tx: Vec<(usize, SrcLoc)> = Vec::new();
                    self.collect_deleted_res_in_block(params, local_res, body, &mut deleted_in_tx);
                    self.report_dangling_refs(subject, branch, &deleted_in_tx);
                }
                StmtKind::Delete { .. } => {
                    // A delete outside any `tx` commits on its own.
                    let mut deleted: Vec<(usize, SrcLoc)> = Vec::new();
                    self.collect_deleted_res_in_block(params, local_res, std::slice::from_ref(st), &mut deleted);
                    self.report_dangling_refs(subject, branch, &deleted);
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

    /// Reports `ref` fields of other resources left dangling by deleting `deleted` rows in one commit.
    fn report_dangling_refs(&mut self, subject: &str, branch: &str, deleted: &[(usize, SrcLoc)]) {
        for &(del_ridx, dloc) in deleted {
            let del_name = self.spec.resources[del_ridx].name.clone();
            // Check if any OTHER resource holds a `ref <del_name>` field and is not deleted in the same commit
            let mut dangling: Vec<(String, String)> = Vec::new();
            for (other_idx, other_r) in self.spec.resources.iter().enumerate() {
                if other_idx == del_ridx {
                    continue;
                }
                if deleted.iter().any(|(d, _)| *d == other_idx) {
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
        let mut roots: Vec<(String, SrcLoc)> = self.spec.actions.iter().map(|a| (a.name.clone(), a.loc)).collect();
        roots.extend(self.spec.events.iter().map(|e| (e.name.clone(), e.loc)));
        let mut memo = std::collections::HashMap::new();
        for (root, root_loc) in roots {
            let worst = worst_retry_chains(&root, &dedup_edges, &mut memo, &mut Vec::new());
            let Some(chain) = &worst[2] else { continue };
            if chain.amp <= 9 {
                continue;
            }
            let mut nodes = vec![root.clone()];
            nodes.extend(chain.path.iter().cloned());
            let retrying_hops = nodes
                .windows(2)
                .filter(|w| dedup_edges.iter().any(|(u, v, r, _)| *u == w[0] && *v == w[1] && *r > 0))
                .count();
            let chain_str = nodes.join(" -> ");
            self.report(
                "RETRY_AMPLIFICATION",
                &root,
                None,
                root_loc,
                &format!(
                    "Retry storm hazard: nested retries along ({}) amplify traffic by {}x ({} retrying layers, > 9x). Keep retries at a single outer boundary.",
                    chain_str, chain.amp, retrying_hops
                ),
                Some(format!(
                    "{{\"chain\":{},\"amplification_factor\":{},\"retrying_layers\":{}}}",
                    json_escape_str(&chain_str),
                    chain.amp,
                    retrying_hops
                )),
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

    fn collect_call_retries(caller: &str, stmts: &[Stmt], out: &mut Vec<(String, String, u32, SrcLoc)>) {
        walk_stmts(stmts, &mut |st| {
            if let StmtKind::Call { callee, retries, .. } | StmtKind::LetCall { callee, retries, .. } = &st.kind {
                out.push((caller.to_string(), callee.clone(), *retries, st.loc));
            }
        });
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
        self.verify_dead_branches();

        // 10c. Confused-Deputy / Privilege Escalation (`CONFUSED_DEPUTY`)
        self.verify_confused_deputy();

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

    fn find_cross_call_after_tx_write(&self, stmts: &[Stmt], owner_sys: Option<usize>) -> Option<String> {
        let mut seen_tx_write = false;
        self.find_cross_call_after(stmts, owner_sys, &mut seen_tx_write)
    }

    /// Program-order scan: the first strict cross-system call made after a committed tx write.
    fn find_cross_call_after(&self, stmts: &[Stmt], owner_sys: Option<usize>, seen_tx_write: &mut bool) -> Option<String> {
        for st in stmts {
            match &st.kind {
                StmtKind::Tx { .. } => {
                    if Self::stmts_have_tx_write(std::slice::from_ref(st)) {
                        *seen_tx_write = true;
                    }
                }
                StmtKind::Call { callee, best_effort, .. } | StmtKind::LetCall { callee, best_effort, .. } => {
                    if *seen_tx_write && !*best_effort {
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
                StmtKind::If { then_body, else_body, .. } => {
                    // Each arm continues from the state before the `if`; afterwards either may have run.
                    let (mut then_seen, mut else_seen) = (*seen_tx_write, *seen_tx_write);
                    for (arm, seen) in [(then_body, &mut then_seen), (else_body, &mut else_seen)] {
                        if let Some(c) = self.find_cross_call_after(arm, owner_sys, seen) {
                            return Some(c);
                        }
                    }
                    *seen_tx_write = then_seen || else_seen;
                }
                _ => {
                    for block in nested_blocks(st) {
                        if let Some(c) = self.find_cross_call_after(block, owner_sys, seen_tx_write) {
                            return Some(c);
                        }
                    }
                }
            }
        }
        None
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

    /// `CONFUSED_DEPUTY`: an action with effects whose permission lets a non-staff,
    /// non-internal actor through while that actor has no authority over an argument row it
    /// mutates. Authority is an `Actor -> R` relation, the row's `ref Actor` field naming the
    /// actor, or an `Actor -> Actor` relation to that field's actor (e.g. a delegate).
    ///
    /// Per resource type `R`, which arguments need authority depends on what the action does:
    /// - every argument it debits (any write other than `x.f = x.f + e`: overwrites, state
    ///   changes, deletes) needs its own authority, since owning one row must not license
    ///   draining another;
    /// - when it only credits (`x.f = x.f + e`), authority over any one `R` argument suffices,
    ///   which keeps `Transfer(src, dst)` guarded by `owner(actor, src)` clean;
    /// - when it writes no `R` argument directly, all `R` arguments count as accessed.
    ///
    /// Types with no notion of ownership (no such relation or field) are skipped.
    fn verify_confused_deputy(&mut self) {
        let staff_gidx = self.spec.groups.iter().position(|g| g.name == "Staff" || g.name == "Admin");
        let internal_gidx = self.spec.groups.iter().position(|g| g.name == "InternalSystem");
        for aidx in 0..self.spec.actions.len() {
            let act_name = self.spec.actions[aidx].name.clone();
            let act_loc = self.spec.actions[aidx].loc;
            let params = self.spec.actions[aidx].params.clone();
            let perms_for_act: Vec<usize> = (0..self.spec.permissions.len())
                .filter(|&i| self.spec.permissions[i].action_idx == Some(aidx))
                .collect();
            let has_effects = self.spec.actions[aidx].branches.iter().any(|b| !b.body.is_empty());
            if perms_for_act.is_empty() || !has_effects {
                continue;
            }
            let writes = self.arg_writes(aidx);

            let mut checked_types: Vec<usize> = Vec::new();
            for p in &params {
                let ValueType::Resource { name: ref rname, res_idx: Some(ridx) } = p.ty else { continue };
                if checked_types.contains(&ridx) {
                    continue;
                }
                checked_types.push(ridx);
                if !self.resource_has_ownership(ridx) {
                    continue;
                }
                let typed_positions: Vec<usize> = (0..params.len())
                    .filter(|&k| matches!(params[k].ty, ValueType::Resource { res_idx: Some(ri), .. } if ri == ridx))
                    .collect();
                let debited: Vec<usize> = typed_positions.iter().copied().filter(|&k| writes[k] == ArgWrite::Debit).collect();
                let written: Vec<usize> = typed_positions.iter().copied().filter(|&k| writes[k] != ArgWrite::None).collect();
                // Each entry is one requirement: the actor must have authority over some row in it.
                let requirements: Vec<Vec<usize>> = if !debited.is_empty() {
                    debited.iter().map(|&k| vec![k]).collect()
                } else if !written.is_empty() {
                    vec![written]
                } else {
                    vec![typed_positions]
                };

                let mut exposed_args: Vec<String> = Vec::new();
                let mut undecided = false;
                for unowned in &requirements {
                    match self.unrelated_actor_permitted_any_aliasing(aidx, &params, &perms_for_act, ridx, unowned, staff_gidx, internal_gidx) {
                        SatResult::Sat(_) => exposed_args.extend(unowned.iter().map(|&k| params[k]._name.clone())),
                        SatResult::Unknown => undecided = true,
                        SatResult::Unsat => {}
                    }
                }
                if !exposed_args.is_empty() {
                    let args = exposed_args.join("', '");
                    let args_json: Vec<String> = exposed_args.iter().map(|a| json_escape_str(a)).collect();
                    self.report(
                        "CONFUSED_DEPUTY",
                        &act_name,
                        None,
                        act_loc,
                        &format!(
                            "Confused-deputy risk: a non-staff actor with no ownership/authorization over '{}' ({}) can invoke '{}' and mutate/access it.",
                            args, rname, act_name
                        ),
                        Some(format!(
                            "{{\"action\":{},\"params\":[{}],\"resource\":{},\"issue\":\"permission allows unrelated non-staff actor\"}}",
                            json_escape_str(&act_name),
                            args_json.join(","),
                            json_escape_str(rname)
                        )),
                    );
                } else if undecided {
                    self.report_inconclusive(&act_name, None, act_loc, "confused-deputy");
                }
            }
        }
    }

    /// Whether actors can own rows of the resource at all: an `Actor -> R` relation or a
    /// `ref Actor` field.
    fn resource_has_ownership(&self, ridx: usize) -> bool {
        let has_owner_relation = self.spec.relations.iter().any(|rel| {
            rel.left_type == ValueType::Actor && matches!(rel.right_type, ValueType::Resource { res_idx: Some(ri), .. } if ri == ridx)
        });
        has_owner_relation || self.spec.resources[ridx].fields.iter().any(|f| f.ty == ValueType::Actor)
    }

    /// How each argument of the action is written directly in its bodies (strongest write wins).
    fn arg_writes(&self, action_idx: usize) -> Vec<ArgWrite> {
        let act = &self.spec.actions[action_idx];
        let mut writes = vec![ArgWrite::None; act.params.len()];
        let mut record = |name: &str, write: ArgWrite| {
            if let Some(k) = act.params.iter().position(|p| p._name == name) {
                writes[k] = writes[k].max(write);
            }
        };
        for br in &act.branches {
            walk_stmts(&br.body, &mut |st| match &st.kind {
                StmtKind::Assign { target_name, field_name, value } => {
                    let write = if Self::is_field_increment(value, target_name, field_name) {
                        ArgWrite::Credit
                    } else {
                        ArgWrite::Debit
                    };
                    record(target_name, write);
                }
                StmtKind::Delete { target_name, by_key: None } => record(target_name, ArgWrite::Debit),
                _ => {}
            });
        }
        writes
    }

    /// `var.field + e` or `e + var.field`: the write only adds to the row's current value.
    fn is_field_increment(value: &Expr, var: &str, field: &str) -> bool {
        let is_own_field = |e: &Expr| {
            matches!(&e.kind, ExprKind::Field { target, field: f, .. }
                if f == field && matches!(&target.kind, ExprKind::Ident { name, .. } if name == var))
        };
        matches!(&value.kind, ExprKind::Binary { op: BinaryOp::Add, lhs, rhs } if is_own_field(lhs) || is_own_field(rhs))
    }

    /// `unrelated_actor_permitted` over every aliasing of the arguments that matter.
    #[allow(clippy::too_many_arguments)]
    fn unrelated_actor_permitted_any_aliasing(
        &mut self,
        action_idx: usize,
        params: &[ParamDecl],
        perms_for_act: &[usize],
        ridx: usize,
        unowned: &[usize],
        staff_gidx: Option<usize>,
        internal_gidx: Option<usize>,
    ) -> SatResult {
        // Same-type arguments may be distinct rows or aliases; concrete rows keep queries small.
        let mut relevant = self.params_mentioned_by_permissions(action_idx, params.len());
        for &k in unowned {
            relevant[k] = true;
        }
        let Some(assignments) = self.param_row_assignments(params, &relevant) else {
            return SatResult::Unknown;
        };
        let mut outcome = SatResult::Unsat;
        for rows in assignments {
            match self.unrelated_actor_permitted(params, perms_for_act, ridx, unowned, &rows, staff_gidx, internal_gidx) {
                SatResult::Sat(m) => return SatResult::Sat(m),
                SatResult::Unknown => outcome = SatResult::Unknown,
                SatResult::Unsat => {}
            }
        }
        outcome
    }

    /// Can a non-staff, non-internal actor (slot 0) without authority over any of the `unowned`
    /// arguments (resource `ridx`, at rows `rows[k]`) pass any of the action's permissions?
    #[allow(clippy::too_many_arguments)]
    fn unrelated_actor_permitted(
        &mut self,
        params: &[ParamDecl],
        perms_for_act: &[usize],
        ridx: usize,
        unowned: &[usize],
        rows: &[usize],
        staff_gidx: Option<usize>,
        internal_gidx: Option<usize>,
    ) -> SatResult {
        self.solver.push();
        if let Some(sg) = staff_gidx {
            self.solver.assert(BoolExpr::not(BoolExpr::Var(self.actor_in_group[sg][0])));
        }
        if let Some(ig) = internal_gidx {
            self.solver.assert(BoolExpr::not(BoolExpr::Var(self.actor_in_group[ig][0])));
        }
        for &k in unowned {
            let no_authority = BoolExpr::not(self.actor_has_authority_over(0, ridx, rows[k]));
            self.solver.assert(no_authority);
        }
        let mut arg_vals = Vec::with_capacity(params.len());
        for (k, ap) in params.iter().enumerate() {
            let val = match ap.ty {
                ValueType::Bool => Val::Bool(BoolExpr::Var(self.solver.fresh_bool())),
                ValueType::Resource { res_idx: Some(_), .. } => Val::Int(LinExpr::constant(rows[k] as i64)),
                ValueType::Actor => {
                    let v = self.solver.fresh_int();
                    Self::assert_domain(&mut self.solver, v, self.actor_count);
                    Val::Int(LinExpr::var(v))
                }
                _ => Val::Int(LinExpr::var(self.solver.fresh_int())),
            };
            arg_vals.push(val);
        }
        let mut any_permission = Vec::new();
        for &pi in perms_for_act {
            let perm = &self.spec.permissions[pi];
            let mut env = Env::new();
            env.push(&perm.param_names[0], Val::Int(LinExpr::constant(0)));
            for (k, val) in arg_vals.iter().enumerate() {
                env.push(&perm.param_names[k + 1], val.clone());
            }
            any_permission.push(self.eval_expr(&mut env, &perm.body).into_bool());
        }
        self.solver.assert(BoolExpr::or(any_permission));
        let result = self.solver.check_sat();
        self.solver.pop();
        result
    }

    /// Actor slot `actor` has authority over row `row` of resource `ridx`: some `Actor -> R`
    /// relation holds, a `ref Actor` field of the row is the actor, or some `Actor -> Actor`
    /// relation links the actor to such a field's actor.
    fn actor_has_authority_over(&self, actor: usize, ridx: usize, row: usize) -> BoolExpr {
        let mut grants = Vec::new();
        for (rel_i, rel) in self.spec.relations.iter().enumerate() {
            if rel.left_type == ValueType::Actor
                && matches!(rel.right_type, ValueType::Resource { res_idx: Some(ri), .. } if ri == ridx)
            {
                grants.push(BoolExpr::Var(self.rel_holds[rel_i][actor][row]));
            }
        }
        for (fidx, field) in self.spec.resources[ridx].fields.iter().enumerate() {
            if field.ty != ValueType::Actor {
                continue;
            }
            let Val::Int(field_actor) = self.pre[ridx].fields[fidx][row].clone() else { continue };
            grants.push(BoolExpr::eq_lin(&field_actor, &LinExpr::constant(actor as i64)));
            for (rel_i, rel) in self.spec.relations.iter().enumerate() {
                if rel.left_type != ValueType::Actor || rel.right_type != ValueType::Actor {
                    continue;
                }
                for other in 0..self.actor_count {
                    grants.push(BoolExpr::and(vec![
                        BoolExpr::eq_lin(&field_actor, &LinExpr::constant(other as i64)),
                        BoolExpr::Var(self.rel_holds[rel_i][actor][other]),
                    ]));
                }
            }
        }
        BoolExpr::or(grants)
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
        self.collected.push(VerifyFinding {
            kind: kind.to_string(),
            subject: subject.to_string(),
            branch: branch.map(|s| s.to_string()),
            rule: None,
            loc,
            message: message.to_string(),
            counterexample_json,
        });
    }
}

/// A call chain below some node and the traffic amplification its retries cause.
#[derive(Clone)]
struct RetryChain {
    amp: u64,
    /// Callees in call order (the starting node excluded).
    path: Vec<String>,
}

/// The worst retry chains starting at `node`, indexed by retrying hops: 0, 1 and 2-or-more.
/// Memoized per node, so shared sub-graphs are explored once (linear in the call graph).
/// Call cycles (reported as ACTION_CALL_CYCLE) are cut at the back edge.
fn worst_retry_chains(
    node: &str,
    edges: &[(String, String, u32, SrcLoc)],
    memo: &mut std::collections::HashMap<String, [Option<RetryChain>; 3]>,
    on_stack: &mut Vec<String>,
) -> [Option<RetryChain>; 3] {
    if let Some(known) = memo.get(node) {
        return known.clone();
    }
    on_stack.push(node.to_string());
    let mut best: [Option<RetryChain>; 3] = [Some(RetryChain { amp: 1, path: Vec::new() }), None, None];
    for (_, callee, retries, _) in edges.iter().filter(|(u, _, _, _)| u == node) {
        if on_stack.contains(callee) {
            continue;
        }
        let below = worst_retry_chains(callee, edges, memo, on_stack);
        for (hops_below, chain) in below.iter().enumerate() {
            let Some(chain) = chain else { continue };
            let hops = (hops_below + usize::from(*retries > 0)).min(2);
            // Chains without any retry amplify nothing; the empty chain already covers them.
            if hops == 0 {
                continue;
            }
            let amp = chain.amp.saturating_mul(1 + u64::from(*retries));
            if best[hops].as_ref().is_none_or(|b| amp > b.amp) {
                let mut path = vec![callee.clone()];
                path.extend(chain.path.iter().cloned());
                best[hops] = Some(RetryChain { amp, path });
            }
        }
    }
    on_stack.pop();
    memo.insert(node.to_string(), best.clone());
    best
}

/// Who spawns or calls whom, over events and actions (see `spawn_call_graph`).
struct SpawnCallGraph {
    adj: Vec<Vec<usize>>,
    /// `(from, to)` for every `spawn` edge; the rest of `adj` are call edges.
    spawn_edges: Vec<(usize, usize)>,
    node_names: Vec<String>,
}

/// A shortest path `from -> ... -> to` (both included), by breadth-first search.
fn graph_path(adj: &[Vec<usize>], from: usize, to: usize) -> Option<Vec<usize>> {
    let mut parent: Vec<Option<usize>> = vec![None; adj.len()];
    let mut visited = vec![false; adj.len()];
    let mut queue = std::collections::VecDeque::from([from]);
    visited[from] = true;
    while let Some(node) = queue.pop_front() {
        if node == to {
            let mut path = vec![to];
            let mut cur = to;
            while let Some(prev) = parent[cur] {
                path.push(prev);
                cur = prev;
            }
            path.reverse();
            return Some(path);
        }
        for &next in &adj[node] {
            if !visited[next] {
                visited[next] = true;
                parent[next] = Some(node);
                queue.push_back(next);
            }
        }
    }
    None
}

/// How an action writes one of its arguments, ordered by severity.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ArgWrite {
    None,
    /// Only `x.f = x.f + e`.
    Credit,
    /// Any other assignment, a state change, or a delete.
    Debit,
}

/// Lock acquisition order across all flows.
struct LockGraph {
    /// `adj[a]` contains `b` when some flow locks a `b` row while holding an `a` row.
    adj: Vec<Vec<usize>>,
    edge_flows: Vec<(usize, usize, String, SrcLoc)>,
    /// `(resource, flow, loc)`: a second row of the same type locked inside an enclosing tx.
    same_type_nested: Vec<(usize, String, SrcLoc)>,
}

/// Program-order state for the TOCTOU scan: state checks made before the first remote call.
#[derive(Clone, Default)]
struct YieldScan {
    checked: Vec<String>,
    yield_call: Option<String>,
}

/// The statement blocks nested directly in `st` (if/else arms, tx and for-loop bodies).
/// Walkers recurse through this so a new block-bearing statement cannot be missed.
fn nested_blocks(st: &Stmt) -> Vec<&[Stmt]> {
    match &st.kind {
        StmtKind::If { then_body, else_body, .. } => vec![then_body, else_body],
        StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => vec![body],
        _ => Vec::new(),
    }
}

/// Visits every statement, including all nested ones, in program order.
fn walk_stmts<'s>(stmts: &'s [Stmt], visit: &mut impl FnMut(&'s Stmt)) {
    for st in stmts {
        visit(st);
        for block in nested_blocks(st) {
            walk_stmts(block, visit);
        }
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

/// Upper bound on the argument aliasings one permission check enumerates (one SMT query
/// each, ~0.1 ms): beyond it the check is reported INCONCLUSIVE instead of running for minutes.
const MAX_ROW_ASSIGNMENTS: usize = 2048;

/// `row_aliasings(count, scope).len()` without building them: partitions of `count`
/// arguments into at most `scope` rows (a sum of Stirling numbers of the second kind).
fn row_aliasing_count(count: usize, scope: usize) -> usize {
    // partitions[k]: ways to split the arguments seen so far into exactly k rows.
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

/// Every way `count` arguments can be assigned rows `0..scope`, up to renaming rows
/// (restricted growth strings): `[0, 0]` (aliased) and `[0, 1]` (distinct) for two arguments.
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
