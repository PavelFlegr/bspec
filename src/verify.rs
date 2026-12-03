use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, Model, SatResult, Solver};

mod flow_checks;
mod summary;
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
    /// What every action and event does, through calls and spawns (shared with the passes,
    /// which also need `&mut self`).
    summary: std::rc::Rc<summary::SpecSummary>,
    /// What a `call` of each action may change, for symbolic execution (built on first use).
    call_effects: std::cell::OnceCell<std::rc::Rc<Vec<symexec::BodyEffects>>>,
    /// `classify_row_writes(owner, false)`, computed once per flow.
    permission_free_writes: std::collections::HashMap<FlowOwner, Vec<RowWrite>>,
    /// Per action: whether a run of it that returns `Ok` passes a commit point (see
    /// `commits_before_ok_return`; built on first use).
    commits_before_ok: std::cell::OnceCell<Vec<bool>>,
}

/// Verifies a resolved, sema-checked spec and returns its findings. Printing them (text or
/// JSON, deduplicated across layer views) is the caller's job; each finding carries its
/// source location, so `_filename` is not needed to place it.
pub fn verify_spec_collect(_filename: &str, spec: &Spec, mut opts: VerifyOptions) -> Vec<VerifyFinding> {
    opts.scope = opts.scope.clamp(2, 8);
    let mut v = Verifier::new(spec, opts, None);
    v.run();
    v.collected
}

/// `verify_spec_collect` with a time budget, for callers that must stay responsive (the web
/// studio). No new check starts after `deadline`; a check already running is not
/// interrupted. Returns the findings so far and whether every check ran.
pub fn verify_spec_collect_until(spec: &Spec, mut opts: VerifyOptions, deadline: std::time::Instant) -> (Vec<VerifyFinding>, bool) {
    opts.scope = opts.scope.clamp(2, 8);
    // Summarizing the flows is bounded by the deadline too: `run` checks it before starting.
    let mut v = Verifier::new(spec, opts, Some(deadline));
    v.run();
    (v.collected, !v.stopped_at_deadline)
}

/// Whether the rules `rule_idxs` of `spec` can hold together in a state with at least one row
/// of every resource: the `RULE_CONTRADICTION` question alone, without the other checks, the
/// flows, or the search for the rule to blame. `None` when undecided: the solver gave up, or
/// `deadline` passed (also while a query ran: the solver is cancelled then).
pub fn rules_satisfiable(spec: &Spec, rule_idxs: &[usize], deadline: Option<std::time::Instant>) -> Option<bool> {
    let check = || {
        let mut v = Verifier::without_flows(spec, VerifyOptions { scope: 3, json_mode: false });
        let rule_exprs: Vec<BoolExpr> = rule_idxs.iter().map(|&i| v.eval_rule(i)).collect();
        match v.rules_hold_in_nonempty_state(&rule_exprs) {
            SatResult::Sat(_) => Some(true),
            SatResult::Unsat => Some(false),
            SatResult::Unknown => None,
        }
    };
    let Some(deadline) = deadline else { return check() };
    if std::time::Instant::now() >= deadline {
        return None;
    }
    let never_cancelled = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let (result, gave_up) = crate::smt::cancellation::run_cancellable(deadline, never_cancelled, check);
    if gave_up {
        None
    } else {
        result
    }
}

/// Whether no actor can pass the permissions of action `action_idx` (only permission `only`,
/// if given) under the rules `rule_idxs` of `spec` alone: the `DEAD_PERMISSION` question,
/// without the flows or the other checks. `None` when the solver gave up.
pub fn permission_dead_under(spec: &Spec, action_idx: usize, only: Option<usize>, rule_idxs: &[usize], scope: usize) -> Option<bool> {
    let mut v = Verifier::without_flows(spec, VerifyOptions { scope, json_mode: false });
    for &r in rule_idxs {
        let rule = v.eval_rule(r);
        v.solver.assert(rule);
    }
    let actor = v.fresh_actor();
    match v.check_action_permitted_for(action_idx, actor, only) {
        SatResult::Sat(_) => Some(false),
        SatResult::Unsat => Some(true),
        SatResult::Unknown => None,
    }
}

impl<'a> Verifier<'a> {
    fn new(spec: &'a Spec, opts: VerifyOptions, deadline: Option<std::time::Instant>) -> Self {
        let mut v = Self::with_summary(spec, opts, summary::SpecSummary::build(spec, deadline));
        v.deadline = deadline;
        v
    }

    /// A verifier for questions about rules only: it skips summarizing the flows.
    fn without_flows(spec: &'a Spec, opts: VerifyOptions) -> Self {
        Self::with_summary(spec, opts, summary::SpecSummary::build(&Spec::default(), None))
    }

    fn with_summary(spec: &'a Spec, mut opts: VerifyOptions, summary: summary::SpecSummary) -> Self {
        opts.scope = opts.scope.clamp(2, 8);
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

        // Group hierarchy: one implication per actor and direct `child -> parent` edge. The
        // transitive closure follows by chaining them (unit propagation), so the encoding stays
        // linear in the declared edges instead of quadratic in the group count.
        let mut group_idx: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
        for (i, g) in spec.groups.iter().enumerate() {
            group_idx.entry(g.name.as_str()).or_insert(i); // the first declaration, like sema
        }
        for (child, g) in spec.groups.iter().enumerate() {
            for parent in g.parents.iter().filter_map(|p| group_idx.get(p.as_str())) {
                if *parent == child {
                    continue;
                }
                for a in 0..actor_count {
                    solver.assert(BoolExpr::implies(
                        BoolExpr::Var(actor_in_group[child][a]),
                        BoolExpr::Var(actor_in_group[*parent][a]),
                    ));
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
            summary: std::rc::Rc::new(summary),
            call_effects: std::cell::OnceCell::new(),
            permission_free_writes: std::collections::HashMap::new(),
            commits_before_ok: std::cell::OnceCell::new(),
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
        // Setup (summaries, solver variables) may already have used up a tight budget.
        if self.out_of_time() {
            return;
        }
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
        self.assert_some_row_of_every_resource();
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

    fn assert_some_row_of_every_resource(&mut self) {
        for r in 0..self.spec.resources.len() {
            let ex = self.pre[r].exists[0].clone();
            self.solver.assert(ex);
        }
    }

    /// Whether `rule_exprs` hold together in a state with a row of every resource (see
    /// `rules_satisfiable`).
    fn rules_hold_in_nonempty_state(&mut self, rule_exprs: &[BoolExpr]) -> SatResult {
        self.solver.push();
        self.assert_some_row_of_every_resource();
        for rule_expr in rule_exprs {
            self.solver.assert(rule_expr.clone());
        }
        let result = self.solver.check_sat();
        self.solver.pop();
        result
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

            // Check that SOME actor (generic or system) can satisfy the permissions, and then
            // each permission on its own: one that can never hold is dead code even when
            // another permission admits callers.
            let perms: Vec<usize> = (0..self.spec.permissions.len()).filter(|&i| self.spec.permissions[i].action_idx == Some(action_idx)).collect();
            self.solver.push();
            let actor_v = self.solver.fresh_int();
            Self::assert_domain(&mut self.solver, actor_v, self.actor_count);
            match self.check_action_permitted_for(action_idx, LinExpr::var(actor_v), None) {
                SatResult::Sat(_) if perms.len() > 1 => {
                    for &pi in &perms {
                        match self.check_action_permitted_for(action_idx, LinExpr::var(actor_v), Some(pi)) {
                            SatResult::Sat(_) => {}
                            SatResult::Unsat => {
                                let perm_name = &self.spec.permissions[pi].name;
                                self.report(
                                    "DEAD_PERMISSION",
                                    &act.name,
                                    None,
                                    act.loc,
                                    &format!(
                                        "Permission '{}' of '{}' can never be satisfied under current rules (another permission still admits callers); it is dead.",
                                        perm_name, act.name
                                    ),
                                    Some(format!("{{\"permission\":{}}}", json_escape_str(perm_name))),
                                )
                            }
                            SatResult::Unknown => {
                                self.report_inconclusive(&act.name, None, act.loc, "permission satisfiability")
                            }
                        }
                    }
                }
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
                let permitted = self.check_action_permitted_for(callee_idx, LinExpr::constant(caller_slot), None);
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

    /// Can `actor_expr` pass some permission of the action (only permission `only`, if given)
    /// for some arguments? Resource arguments of one type may be distinct rows or the same
    /// row, so every aliasing is tried (see `param_row_choices`).
    fn check_action_permitted_for(&mut self, action_idx: usize, actor_expr: LinExpr, only: Option<usize>) -> SatResult {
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

    /// The runs a query over the action's arguments needs: one per aliasing of the
    /// `relevant` arguments with concrete rows (`Some(rows)`, see `param_row_assignments`),
    /// or, beyond `MAX_ROW_ASSIGNMENTS` of them, one run with symbolic rows (`None`: covers
    /// every aliasing, but its case splits over the row slots often exhaust the solver's
    /// budget, so it tends to come back Unknown).
    fn param_row_choices(&self, params: &[ParamDecl], relevant: &[bool]) -> Vec<Option<Vec<usize>>> {
        match self.param_row_assignments(params, relevant) {
            Some(assignments) => assignments.into_iter().map(Some).collect(),
            None => vec![None],
        }
    }

    /// The value of resource argument `k` in a run (`rows`: see `param_row_choices`): its
    /// concrete row, or a fresh row variable.
    fn param_row_value(&mut self, rows: Option<&[usize]>, k: usize) -> LinExpr {
        match rows {
            Some(rows) => LinExpr::constant(rows[k] as i64),
            None => match self.fresh_row() {
                Val::Int(row) => row,
                Val::Bool(_) => unreachable!("rows are integers"),
            },
        }
    }

    /// `holds(slot)` for the row `row` denotes: a case split over the slots when it is symbolic.
    fn at_row(&self, row: &LinExpr, mut holds: impl FnMut(usize) -> BoolExpr) -> BoolExpr {
        if row.terms.is_empty() {
            return holds(row.constant as usize);
        }
        BoolExpr::or(
            (0..self.opts.scope)
                .map(|slot| BoolExpr::and(vec![BoolExpr::eq_lin(row, &LinExpr::constant(slot as i64)), holds(slot)]))
                .collect(),
        )
    }

    /// Row choices for every resource argument (`rows[k]`, unused for other types): the
    /// cartesian product of each resource type's aliasings (see `row_aliasings`) over the
    /// `relevant` arguments. Each choice costs an SMT query, so only arguments a query
    /// constrains need distinguishing: the others sit on row 0 of their type, which is either
    /// the first relevant argument's row or a row the argument needs anyway, so it adds no
    /// constraint. `None` when more than `MAX_ROW_ASSIGNMENTS` choices remain.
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
                    // Any actor (generic or system) may be passed, not just slot 0.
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
            // A handler for a parent state also receives the child states a lower layer maps to
            // it (`map Retrying -> Pending`): that is what the mapping means to the upper layer.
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
                let permitted = self.check_action_permitted_for(callee_idx, LinExpr::constant(caller_slot), None);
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
        let mut all_writes: Vec<FlowWrite> = Vec::new();
        let summary = std::rc::Rc::clone(&self.summary);

        // Analyze every action branch
        for aidx in 0..self.spec.actions.len() {
            if self.out_of_time() {
                return;
            }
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

            for (bidx, br) in branches.iter().enumerate() {
                let br_label = match &br.subcode {
                    Some(sc) => format!("on {}(\"{}\")", br.category.as_str(), sc),
                    None => format!("on {}", br.category.as_str()),
                };
                // Header calls and spawns included: they run on every execution like body statements.
                let effects = summary.branch(aidx, bidx);
                let stmts = effects.stmts();
                if stmts.is_empty() {
                    continue;
                }
                let flow_label = format!("{} :: {}", act_name, br_label);
                let mut local_writes = Vec::new();
                // The scan asks which `tx` a statement runs in, so it sees header effects after
                // the body: at a `return` inside a `tx` they run once that `tx` has committed.
                let scanned = effects.effects_last();
                self.scan_flow_stmts(
                    &act_name,
                    Some(&br_label),
                    &flow_label,
                    owner_sys,
                    &owner_sys_name,
                    &params,
                    &self.row_var_bindings(&params, scanned),
                    scanned,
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
                        self.report_split_tx_key_hazard("Action", &act_name, &br_label, br.loc, k, stmts);
                    } else {
                        // Natural idempotency (no key): prove f(f(x)) == f(x) via SMT
                        let flow = symexec::Flow {
                            subject: act_name.clone(),
                            branch: br_label.clone(),
                            params: params.clone(),
                            entry_state: None,
                            body: stmts.to_vec(),
                        };
                        self.check_flow_idempotency(&flow);
                    }
                }
            }
        }

        // Analyze every event handler
        for eidx in 0..self.spec.events.len() {
            if self.out_of_time() {
                return;
            }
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

            for (hidx, h) in handlers.iter().enumerate() {
                let h_label = format!("on {}", h.state_name);
                let effects = summary.handler(eidx, hidx);
                let stmts = effects.stmts();
                if stmts.is_empty() {
                    continue;
                }
                let flow_label = format!("{} :: {}", ev_name, h_label);
                let mut local_writes = Vec::new();
                // Header effects after the body, outside every `tx` (as for actions above).
                let scanned = effects.effects_last();
                self.scan_flow_stmts(
                    &ev_name,
                    Some(&h_label),
                    &flow_label,
                    owner_sys,
                    &owner_sys_name,
                    &params,
                    &self.row_var_bindings(&params, scanned),
                    scanned,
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
                        self.report_split_tx_key_hazard("Event", &ev_name, &h_label, h.loc, k, stmts);
                    } else {
                        // A handler that moves the primary row into a state whose handler does
                        // nothing is idempotent by dispatch: redelivery hits the no-op handler.
                        match self.dispatch_idempotency(eidx, hidx, &primary_var) {
                            DispatchIdempotency::NoOpOnRedelivery => {}
                            DispatchIdempotency::SplitTx(txs) => self.report(
                                "SPLIT_TX_IDEMPOTENCY_HAZARD",
                                &ev_name,
                                Some(&h_label),
                                h.loc,
                                &format!(
                                    "Event '{}' relies on moving '{}' out of '{}' to make redelivery a no-op, but commits side effects in an earlier transaction ({}). A crash between them makes redelivery repeat those effects; make the state change in the same `tx` as the effects.",
                                    ev_name,
                                    primary_var,
                                    h.state_name,
                                    txs.describe()
                                ),
                                Some(format!(
                                    "{{\"dispatch_state\":{},\"transaction_count\":{},\"sequential_txs\":[{}]}}",
                                    json_escape_str(&h.state_name),
                                    txs.count,
                                    txs.labels.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(",")
                                )),
                            ),
                            DispatchIdempotency::NotShown => {
                                let flow = self.event_handler_flow(eidx, hidx);
                                self.check_flow_idempotency(&flow);
                            }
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

        // Cross-flow concurrent write-write race check on same (Resource, field). Two flows
        // race on a cell when both write it, at least one of those writes is unlocked, and no
        // shared distributed lock serializes them. Writes are grouped per cell and per flow,
        // and each flow is reported once per cell with every later flow it races with.
        let mut cells: Vec<Vec<CellWriter>> = Vec::new();
        let mut cell_index: std::collections::HashMap<(&str, &str), usize> = std::collections::HashMap::new();
        let mut writer_index: std::collections::HashMap<(usize, &str), usize> = std::collections::HashMap::new();
        for (i, w) in all_writes.iter().enumerate() {
            let cell = *cell_index.entry((&w.res_name, &w.field_name)).or_insert_with(|| {
                cells.push(Vec::new());
                cells.len() - 1
            });
            let writers = &mut cells[cell];
            let writer = *writer_index.entry((cell, &w.flow_label)).or_insert_with(|| {
                writers.push(CellWriter { first_write: i, first_unlocked_write: None });
                writers.len() - 1
            });
            if !w.locked && writers[writer].first_unlocked_write.is_none() {
                writers[writer].first_unlocked_write = Some(i);
            }
        }
        for writers in &cells {
            for (pos, a) in writers.iter().enumerate() {
                let write_a = &all_writes[a.representative()];
                let racing: Vec<&FlowWrite> = writers[pos + 1..]
                    .iter()
                    .filter(|b| {
                        let write_b = &all_writes[b.representative()];
                        (a.first_unlocked_write.is_some() || b.first_unlocked_write.is_some())
                            // Mutually exclusive if both flows hold the same named distributed lock (e.g. ShedLock)
                            && !(write_a.distributed_lock.is_some() && write_a.distributed_lock == write_b.distributed_lock)
                    })
                    .map(|b| &all_writes[b.representative()])
                    .collect();
                if !racing.is_empty() {
                    self.report_write_race(write_a, &racing);
                }
            }
        }
    }

    /// One `CONCURRENT_WRITE_RACE` for flow `a`'s write to a cell and the writes of the later
    /// flows that race with it (each flow's `CellWriter::representative`; the first
    /// `MAX_LISTED_FLOWS` named, the JSON counts all). Located at an unlocked write: `a`'s if
    /// it has one, else the first racing flow's.
    fn report_write_race(&mut self, a: &FlowWrite, others: &[&FlowWrite]) {
        let Some(b) = others.first() else { return };
        let at = if a.locked { *b } else { a };
        let listed: Vec<&str> = others.iter().take(MAX_LISTED_FLOWS).map(|w| w.flow_label.as_str()).collect();
        let mut between = listed.iter().map(|l| format!("'{}'", l)).collect::<Vec<_>>().join(", ");
        if others.len() > listed.len() {
            between.push_str(&format!(" and {} more flows", others.len() - listed.len()));
        }
        self.report(
            "CONCURRENT_WRITE_RACE",
            &at.subject,
            at.branch.as_deref(),
            at.loc,
            &format!(
                "Concurrent write race on '{}.{}' between '{}' and {} without mutually locking `tx locks(...)` on both flows.",
                a.res_name, a.field_name, a.flow_label, between
            ),
            Some(format!(
                "{{\"resource\":{},\"field\":{},\"flow_a\":{},\"flow_b\":{},\"flow_a_locked\":{},\"flow_b_locked\":{},\"racing_flow_count\":{}}}",
                json_escape_str(&a.res_name),
                json_escape_str(&a.field_name),
                json_escape_str(&a.flow_label),
                json_escape_str(&b.flow_label),
                a.locked,
                b.locked,
                others.len()
            )),
        );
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
        rows: &[(String, usize)],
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
                        rows,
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
                        subject, branch, flow_label, owner_sys, owner_sys_name, params, rows,
                        then_body, active_tx, active_locks, is_idem, caller_idem_key, writes_out,
                    );
                    self.scan_flow_stmts(
                        subject, branch, flow_label, owner_sys, owner_sys_name, params, rows,
                        else_body, active_tx, active_locks, is_idem, caller_idem_key, writes_out,
                    );
                }
                StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                    if let Some(target_act) = self.spec.actions.iter().find(|a| a.name == *callee) {
                        let target_is_idem = target_act.idempotent;
                        let target_idem_key = target_act.idempotency_key.clone();
                        let target_key_idx = target_idem_key
                            .as_ref()
                            .and_then(|k| target_act.params.iter().position(|p| &p._name == k));

                        if let Some(tx_name) = active_tx {
                            // Also through the callee's own calls: the tx stays open meanwhile.
                            let remote = self.reaches_cross_system_call(callee, owner_sys, false, &mut Vec::new());
                            if let Some(path) = remote {
                                let remote_name = path.rsplit(" -> ").next().unwrap_or(callee);
                                let remote_sys_name = self
                                    .spec
                                    .actions
                                    .iter()
                                    .find(|a| a.name == remote_name)
                                    .and_then(|a| a.system_idx)
                                    .map(|i| self.spec.systems[i].name.clone())
                                    .unwrap_or_default();
                                self.report(
                                    "CROSS_SYSTEM_TX",
                                    subject,
                                    branch,
                                    st.loc,
                                    &format!(
                                        "Cross-system call '{}' ({}) inside transaction '{}' of '{}'. Move remote calls outside `tx` or use an outbox `spawn`.",
                                        path, remote_sys_name, tx_name, owner_sys_name
                                    ),
                                    Some(format!(
                                        "{{\"tx\":{},\"caller_system\":{},\"callee\":{},\"call_path\":{},\"callee_system\":{}}}",
                                        json_escape_str(tx_name),
                                        json_escape_str(owner_sys_name),
                                        json_escape_str(callee),
                                        json_escape_str(&path),
                                        json_escape_str(&remote_sys_name)
                                    )),
                                );
                            }
                        }
                        if is_idem && !target_is_idem {
                            self.check_idempotent_call(subject, branch, st.loc, callee);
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
                        let ev_is_idem = ev.idempotent;
                        let ev_idem_key = ev.idempotency_key.clone();
                        let ev_key_idx = ev_idem_key
                            .as_ref()
                            .and_then(|k| ev.params.iter().position(|p| &p._name == k));
                        if is_idem && !ev_is_idem {
                            self.check_idempotent_spawn(subject, branch, st.loc, event_name);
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
                    let res_name = self.row_var_res_name(rows, target_name);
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
                StmtKind::Create { res_name, .. } => {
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
                StmtKind::Upsert { res_name, .. } => {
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
                        self.row_var_res_name(rows, target_name)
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
                StmtKind::ForQuery { body, .. } => {
                    self.scan_flow_stmts(
                        subject, branch, flow_label, owner_sys, owner_sys_name, params, rows,
                        body, active_tx, active_locks, is_idem, caller_idem_key, writes_out,
                    );
                }
                StmtKind::Assume { .. } | StmtKind::Return { .. } | StmtKind::Query { .. } => {}
            }
        }
    }

    /// `NON_IDEMPOTENT_DEPENDENCY` when an idempotent flow calls a non-idempotent action
    /// that has effects (writes, creates or spawns, itself or through its callees and the
    /// events it spawns, headers included).
    fn check_idempotent_call(&mut self, subject: &str, branch: Option<&str>, loc: SrcLoc, callee: &str) {
        let Some(target) = self.spec.actions.iter().position(|a| a.name == callee) else { return };
        if self.spec.actions[target].idempotent || !self.summary.actions[target].has_effects() {
            return;
        }
        self.report(
            "NON_IDEMPOTENT_DEPENDENCY",
            subject,
            branch,
            loc,
            &format!(
                "Idempotent '{}' calls non-idempotent action '{}'. Mark '{}' as `idempotent` or isolate side effects.",
                subject, callee, callee
            ),
            Some(format!("{{\"caller\":{},\"callee\":{}}}", json_escape_str(subject), json_escape_str(callee))),
        );
    }

    /// `NON_IDEMPOTENT_DEPENDENCY` when an idempotent flow spawns a non-idempotent event that
    /// has effects (see `check_idempotent_call`).
    fn check_idempotent_spawn(&mut self, subject: &str, branch: Option<&str>, loc: SrcLoc, event_name: &str) {
        let Some(target) = self.spec.events.iter().position(|e| e.name == event_name) else { return };
        if self.spec.events[target].idempotent || !self.summary.events[target].has_effects() {
            return;
        }
        self.report(
            "NON_IDEMPOTENT_DEPENDENCY",
            subject,
            branch,
            loc,
            &format!(
                "Idempotent '{}' spawns non-idempotent event '{}'. Duplicate execution may trigger duplicate downstream effects.",
                subject, event_name
            ),
            Some(format!("{{\"caller\":{},\"spawned_event\":{}}}", json_escape_str(subject), json_escape_str(event_name))),
        );
    }

    /// The cells `call callee(...)` may write (directly or through its calls) on the row
    /// passed as argument `param_idx`.
    fn param_cells_written(&self, callee: &str, param_idx: usize) -> Vec<symexec::Cell> {
        let Some(callee) = self.summary.action_named(self.spec, callee) else { return Vec::new() };
        callee.writes.iter().filter(|(row, _)| *row == summary::RowRef::Param(param_idx)).map(|&(_, cell)| cell).collect()
    }

    /// The resource name of a row variable, or the name itself when it is not a row (a
    /// resource type in `locks(Account)`/`delete Account by(k)`).
    fn row_var_res_name(&self, rows: &[(String, usize)], name: &str) -> String {
        match Self::row_var_res(rows, name) {
            Some(ridx) => self.spec.resources[ridx].name.clone(),
            None => name.to_string(),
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

    /// `SPLIT_TX_IDEMPOTENCY_HAZARD` for a keyed idempotent flow that commits more than one
    /// transaction on some path.
    fn report_split_tx_key_hazard(&mut self, kind: &str, subject: &str, branch: &str, loc: SrcLoc, key: &str, body: &[Stmt]) {
        let txs = summary::sequential_txs(self.spec, &self.summary, body);
        if txs.count <= 1 {
            return;
        }
        self.report(
            "SPLIT_TX_IDEMPOTENCY_HAZARD",
            subject,
            Some(branch),
            loc,
            &format!(
                "{} '{}' uses idempotency key '{}' but executes {} sequential transactions ({}) on one path. A crash between transactions can break key-based deduplication.",
                kind,
                subject,
                key,
                txs.count,
                txs.describe()
            ),
            Some(format!(
                "{{\"idempotency_key\":{},\"transaction_count\":{},\"sequential_txs\":[{}]}}",
                json_escape_str(key),
                txs.count,
                txs.labels.iter().map(|s| json_escape_str(s)).collect::<Vec<_>>().join(",")
            )),
        );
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

    /// Whether duplicate delivery of handler `h` is a no-op by dispatch: the handler leaves the
    /// primary row in another state whose handler does nothing. Requires that
    /// - the transition is unconditional, the name still means the parameter (not rebound),
    ///   and no `return` can skip it,
    /// - nothing else may change the state of a row of the primary's type, which may be the
    ///   primary row itself: no other row of the type written by the handler (aliased
    ///   parameters, loop rows, queried rows), no call that receives the row or finds rows of
    ///   the type itself, and no spawned event (body or header, transitively),
    /// - every side effect commits with the transition or after it: effects committed in an
    ///   earlier transaction are repeated when a crash before the transition causes redelivery.
    fn dispatch_idempotency(&self, eidx: usize, hidx: usize, primary_var: &str) -> DispatchIdempotency {
        let ev = &self.spec.events[eidx];
        let h = &ev.handlers[hidx];
        let params = &ev.params;
        let effects = self.summary.handler(eidx, hidx);
        let stmts = effects.stmts();
        let rebound = self.row_var_bindings(params, stmts).iter().filter(|(v, _)| v == primary_var).count() > 1;
        let Some(next_state) = Self::find_state_transition(stmts, primary_var) else {
            return DispatchIdempotency::NotShown;
        };
        let next_is_noop = ev
            .handlers
            .iter()
            .any(|oh| oh.state_name == next_state && oh.body.is_empty() && oh.calls.is_empty() && oh.spawns.is_empty());
        if rebound
            || next_state == h.state_name
            || !next_is_noop
            || Self::has_return(stmts)
            || self.passes_row_to_state_writer(stmts, primary_var)
            || self.other_state_writes(eidx, hidx, primary_var)
        {
            return DispatchIdempotency::NotShown;
        }
        // `find_state_transition` succeeded, so the last top-level statement assigning the
        // state holds the final transition.
        let Some(transition_at) = stmts.iter().rposition(|st| Self::assigns_state_anywhere(std::slice::from_ref(st), primary_var))
        else {
            return DispatchIdempotency::NotShown;
        };
        if self.has_side_effects(&stmts[..transition_at]) {
            return DispatchIdempotency::SplitTx(summary::sequential_txs(self.spec, &self.summary, stmts));
        }
        DispatchIdempotency::NoOpOnRedelivery
    }

    /// Whether handler `h` may change the state of a row of its primary parameter's type other
    /// than by its own assignments to the primary row: such a row may be the primary row.
    fn other_state_writes(&self, eidx: usize, hidx: usize, primary_var: &str) -> bool {
        let ev = &self.spec.events[eidx];
        let Some(primary) = ev.params.iter().position(|p| p._name == primary_var) else { return true };
        let Some(primary_type) = summary::row_type(self.spec, &ev.params, summary::RowRef::Param(primary)) else { return true };
        let effects = self.summary.summarize_branch(self.spec, &ev.params, self.summary.handler(eidx, hidx));
        let is_primary_type = |row| summary::row_type(self.spec, &ev.params, row) == Some(primary_type);
        // The handler's own `primary.state = ...` (and calls passing the primary, checked by
        // `passes_row_to_state_writer`) show up as writes of `Param(primary)`.
        effects.writes.iter().any(|&(row, cell)| cell == symexec::Cell::State && row != summary::RowRef::Param(primary) && is_primary_type(row))
            || effects.later_writes.iter().any(|&(row, cell)| cell == symexec::Cell::State && is_primary_type(row))
    }

    fn has_return(stmts: &[Stmt]) -> bool {
        let mut found = false;
        walk_stmts(stmts, &mut |st| found |= matches!(st.kind, StmtKind::Return { .. }));
        found
    }

    /// Whether some call in `stmts` passes `var` to an action that may write its state.
    fn passes_row_to_state_writer(&self, stmts: &[Stmt], var: &str) -> bool {
        let mut found = false;
        walk_stmts(stmts, &mut |st| {
            if let StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } = &st.kind {
                found |= args.iter().enumerate().any(|(i, arg)| {
                    matches!(&arg.kind, ExprKind::Ident { name, .. } if name == var)
                        && self.param_cells_written(callee, i).iter().any(|c| matches!(c, symexec::Cell::State | symexec::Cell::Alive))
                });
            }
        });
        found
    }

    /// Whether `stmts` write rows, spawn events, or call actions that have bodies.
    fn has_side_effects(&self, stmts: &[Stmt]) -> bool {
        let mut found = false;
        walk_stmts(stmts, &mut |st| {
            found |= match &st.kind {
                StmtKind::Assign { .. }
                | StmtKind::Create { .. }
                | StmtKind::Upsert { .. }
                | StmtKind::Delete { .. }
                | StmtKind::Spawn { .. } => true,
                StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => self
                    .spec
                    .actions
                    .iter()
                    .position(|a| a.name == *callee)
                    .is_none_or(|cidx| self.summary.branch_stmts(cidx).any(|stmts| !stmts.is_empty())),
                _ => false,
            }
        });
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
        for (aidx, act) in self.spec.actions.iter().enumerate() {
            for (br, stmts) in act.branches.iter().zip(self.summary.branch_stmts(aidx)) {
                if stmts.is_empty() {
                    continue;
                }
                flows.push(Flow {
                    label: format!("{} :: on {}", act.name, br.category.as_str()),
                    params: act.params.clone(),
                    body: stmts.to_vec(),
                    dispatch_var: None,
                });
            }
        }
        for (eidx, ev) in self.spec.events.iter().enumerate() {
            let dispatch_var = Self::event_primary_param(ev).map(|(name, _)| name);
            for (h, stmts) in ev.handlers.iter().zip(self.summary.handler_stmts(eidx)) {
                if stmts.is_empty() {
                    continue;
                }
                flows.push(Flow {
                    label: format!("{} :: on {}", ev.name, h.state_name),
                    params: ev.params.clone(),
                    body: stmts.to_vec(),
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

        // 6b. Multi-step TOCTOU Interleaving check: a row's state checked (assume, guard, query
        // filter, event dispatch) and then written after a remote call without a re-check that
        // dominates the write, while some other flow can change that resource's state.
        for Flow { label, params, body, dispatch_var } in &flows {
            if self.out_of_time() {
                return;
            }
            let (subject, branch) = label.split_once(" :: ").unwrap_or((label.as_str(), ""));
            let row_vars = self.row_var_bindings(params, body);
            let mut checks = StateChecks::default();
            if let Some(var) = dispatch_var {
                checks.check(var);
            }
            let mut scan = StaleCheckScan::default();
            self.scan_stale_state_checks(body, false, &mut checks, &mut scan);
            // Loop bodies may be scanned more than once; report each write once.
            let mut seen = std::collections::HashSet::new();
            let stale: Vec<StaleWrite> = scan.out.into_iter().filter(|w| seen.insert((w.var.clone(), loc_key(w.loc)))).collect();
            for StaleWrite { var, yield_call, via_call, loc } in stale {
                let Some(ridx) = Self::row_var_res(&row_vars, &var) else {
                    continue;
                };
                let rname = &self.spec.resources[ridx].name;
                let Some((_, other_flow, eff)) = res_mutators.iter().find(|(rr, _, _)| *rr == ridx) else {
                    continue;
                };
                let write = match &via_call {
                    Some(callee) => format!("call {} writes {}", callee, var),
                    None => format!("mutates {}", var),
                };
                self.report(
                    "TOCTOU_INTERLEAVING_BUG",
                    subject,
                    Some(branch),
                    loc,
                    &format!(
                        "Stale state check on '{}' ({}) across remote call '{}': '{}' can interleave ({}) before the write ({}). Re-check '{}.state' inside the `tx` that writes it, before the write.",
                        var, rname, yield_call, other_flow, eff, write, var
                    ),
                    Some(format!(
                        "{{\"resource\":{},\"trace\":[\"1. {} checks {}.state\",\"2. {} yields at call {}\",\"3. {} interleaves ({})\",\"4. {} {} under stale state\"]}}",
                        json_escape_str(rname),
                        subject, var,
                        subject, yield_call,
                        other_flow, eff,
                        subject, write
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

    /// Program-order scan for writes to a row whose latest state check was made before a
    /// remote call. A check is an `assume` or an `if` guard over `row.state` (for the
    /// statements it dominates), a `state` filter of the query that bound the row, or event
    /// dispatch. Calls inside a `tx` run within its atomic section and do not yield. A write is
    /// an assignment, a `delete`, or passing the row to a call that (transitively) writes it.
    ///
    /// Returns whether the block can fall through: a path that hit a `return` ends there, so
    /// what it did (e.g. a header call run before the `return`) does not reach later statements.
    fn scan_stale_state_checks(&self, stmts: &[Stmt], in_tx: bool, checks: &mut StateChecks, scan: &mut StaleCheckScan) -> bool {
        for st in stmts {
            match &st.kind {
                StmtKind::Return { .. } => return false,
                StmtKind::Assume { cond } => {
                    let mut vars = Vec::new();
                    Self::collect_checked_state_vars(cond, &mut vars);
                    vars.iter().for_each(|v| checks.check(v));
                }
                StmtKind::If { cond, then_body, else_body } => {
                    let mut vars = Vec::new();
                    Self::collect_checked_state_vars(cond, &mut vars);
                    // The state after the `if` joins the arms that fall through.
                    let mut after: Option<StateChecks> = None;
                    for arm in [then_body, else_body] {
                        let mut arm_checks = checks.clone();
                        vars.iter().for_each(|v| arm_checks.check(v));
                        if self.scan_stale_state_checks(arm, in_tx, &mut arm_checks, scan) {
                            match &mut after {
                                None => after = Some(arm_checks),
                                Some(joined) => joined.merge(&arm_checks),
                            }
                        }
                    }
                    match after {
                        Some(joined) => *checks = joined,
                        None => return false,
                    }
                }
                StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                    for (arg, param_idx) in args.iter().zip(0..) {
                        let ExprKind::Ident { name, .. } = &arg.kind else { continue };
                        if let Some(yield_call) = checks.stale_since(name) {
                            if !self.param_cells_written(callee, param_idx).is_empty() {
                                scan.out.push(StaleWrite { var: name.clone(), yield_call, via_call: Some(callee.clone()), loc: st.loc });
                            }
                        }
                    }
                    if !in_tx {
                        checks.yield_at(callee);
                    }
                    if let StmtKind::LetCall { var_name, .. } = &st.kind {
                        checks.forget(var_name);
                    }
                }
                StmtKind::Assign { target_name, .. } | StmtKind::Delete { target_name, by_key: None } => {
                    if let Some(yield_call) = checks.stale_since(target_name) {
                        scan.out.push(StaleWrite { var: target_name.clone(), yield_call, via_call: None, loc: st.loc });
                    }
                }
                StmtKind::Query { var_name: Some(var), filter_cols, .. } => {
                    checks.forget(var);
                    if filter_cols.iter().any(|c| c == "state") {
                        checks.check(var);
                    }
                }
                StmtKind::Create { var_name: Some(var), .. } | StmtKind::Upsert { var_name: Some(var), .. } => checks.forget(var),
                StmtKind::Tx { body, .. } => {
                    if !self.scan_stale_state_checks(body, true, checks, scan) {
                        return false;
                    }
                }
                StmtKind::ForQuery { var_name, filter_cols, body, .. } => {
                    let filters_state = filter_cols.iter().any(|c| c == "state");
                    *checks = self.scan_loop_stale_checks(st.loc, var_name, filters_state, body, in_tx, checks, scan);
                }
                _ => {}
            }
        }
        true
    }

    /// Scans a `for` loop for stale writes and returns the state after it. An iteration starts
    /// from the state before the loop joined with the state after any number of iterations (a
    /// call in one iteration makes checks stale for the next), so the body is rescanned until
    /// that entry state stops changing. The entry state a loop was last scanned with is
    /// memoized: re-entering it (from an enclosing loop's next iteration) with nothing new
    /// skips the body, which keeps nested loops polynomial instead of `2^depth` rescans.
    #[allow(clippy::too_many_arguments)]
    fn scan_loop_stale_checks(
        &self,
        loc: SrcLoc,
        var_name: &str,
        filters_state: bool,
        body: &[Stmt],
        in_tx: bool,
        before: &StateChecks,
        scan: &mut StaleCheckScan,
    ) -> StateChecks {
        let key = loc_key(loc);
        let mut entry = before.clone();
        if let Some(seen_entry) = scan.loop_entries.get(&key) {
            let mut joined = seen_entry.clone();
            joined.merge(before);
            if joined == *seen_entry {
                return joined;
            }
            entry = joined;
        }
        loop {
            let mut iteration = entry.clone();
            iteration.forget(var_name);
            if filters_state {
                iteration.check(var_name);
            }
            // An iteration that returns starts no further one and does not leave the loop
            // normally: only completed iterations carry their state on.
            let completed = self.scan_stale_state_checks(body, in_tx, &mut iteration, scan);
            // The loop variable is out of scope after the body.
            iteration.forget(var_name);
            let mut next = entry.clone();
            if completed {
                next.merge(&iteration);
            }
            if next == entry {
                // Zero or more iterations: the fixpoint already joins the state before the loop.
                scan.loop_entries.insert(key, entry.clone());
                return entry;
            }
            entry = next;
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
        let mut lock_walk = LockWalk::default();

        // Collect all flows (actions + events), header calls and spawns included once, after
        // the body (`effects_last`): outside the branch's locks and commit units.
        let mut all_flows: Vec<(String, String, Vec<ParamDecl>, Vec<Stmt>)> = Vec::new();
        for (aidx, act) in self.spec.actions.iter().enumerate() {
            for (br, stmts) in act.branches.iter().zip(self.summary.branch_stmts_effects_last(aidx)) {
                if stmts.is_empty() {
                    continue;
                }
                let bl = format!("on {}", br.category.as_str());
                all_flows.push((act.name.clone(), bl, act.params.clone(), stmts.to_vec()));
            }
        }
        for (eidx, ev) in self.spec.events.iter().enumerate() {
            for (h, stmts) in ev.handlers.iter().zip(self.summary.handler_stmts_effects_last(eidx)) {
                if stmts.is_empty() {
                    continue;
                }
                all_flows.push((ev.name.clone(), format!("on {}", h.state_name), ev.params.clone(), stmts.to_vec()));
            }
        }

        for (subject, branch_label, params, body) in &all_flows {
            if self.out_of_time() {
                return;
            }
            let flow_label = format!("{} :: {}", subject, branch_label);

            // 8a. Lock-ordering edges (both multi-arg `locks(a, b)` and nested `tx locks(a) { tx locks(b) }`)
            let rows = self.row_var_bindings(params, body);
            let mut events = Vec::new();
            lock_walk.call_stack = vec![subject.clone()];
            self.collect_lock_events(&rows, body, &[], &mut lock_walk, &mut events);
            for ev in events {
                let label = format!("{}{}", flow_label, ev.via);
                match ev.kind {
                    LockEventKind::Order(from, to) => {
                        if !locks.adj[from].contains(&to) {
                            locks.adj[from].push(to);
                            locks.edge_flows.push((from, to, label, ev.loc));
                        }
                    }
                    LockEventKind::SameTypeNested(ridx) => locks.same_type_nested.push((ridx, label, ev.loc)),
                    LockEventKind::Unresolved(name) => {
                        self.report_inconclusive(subject, Some(branch_label), ev.loc, &format!("lock-order (unresolved lock '{}')", name))
                    }
                }
            }

            // 8b. Dual-write / missing transactional outbox check
            // A header `on Ok spawns X` is part of `body` as a `spawn X` after the body: it is
            // published when the branch completes, after its transactions commit.
            if self.flow_commits_writes(body) {
                let mut outside_spawns: Vec<LooseSpawn> = Vec::new();
                self.collect_loose_spawns(body, None, &mut outside_spawns);
                for LooseSpawn { event: ev_name, via, loc: sloc } in outside_spawns {
                    let (published, fix) = match &via {
                        None => (String::new(), format!("move `spawn {}` into the `tx` body that writes", ev_name)),
                        Some(callee) => (format!(" by '{}'", callee), format!("call '{}' inside the `tx` that writes", callee)),
                    };
                    self.report(
                        "DUAL_WRITE_HAZARD",
                        subject,
                        Some(branch_label),
                        sloc,
                        &format!(
                            "Dual-write hazard: '{}' is spawned{} outside the transaction that mutates DB state. A crash between DB commit and broker publish will drop the event; {} (transactional outbox).",
                            ev_name, published, fix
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
            self.check_dangling_deletes(subject, branch_label, &rows, body);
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
            if self.out_of_time() {
                return;
            }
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

    /// The resource of a row variable bound in a flow (parameter, query, loop, create, upsert or
    /// resource-returning `let x = call`), as listed by `row_var_bindings`.
    fn row_var_res(rows: &[(String, usize)], name: &str) -> Option<usize> {
        rows.iter().rev().find(|(v, _)| v == name).map(|&(_, ridx)| ridx)
    }

    /// Resolves a `locks(...)` name: a row variable, else a whole resource type. Sema guarantees
    /// one of them, so `None` only for a lock the verifier cannot model.
    fn resolve_lock(&self, rows: &[(String, usize)], name: &str) -> Option<HeldLock> {
        if let Some(res) = Self::row_var_res(rows, name) {
            return Some(HeldLock { res, row: Some(name.to_string()) });
        }
        let res = self.spec.resources.iter().position(|r| r.name == name)?;
        Some(HeldLock { res, row: None })
    }

    /// Lock events of `stmts` given the locks enclosing `tx`s already hold. `rows` maps the
    /// flow's row variables to their resource.
    fn collect_lock_events(
        &self,
        rows: &[(String, usize)],
        stmts: &[Stmt],
        held: &[HeldLock],
        walk: &mut LockWalk,
        out: &mut Vec<LockEvent>,
    ) {
        for st in stmts {
            match &st.kind {
                StmtKind::Tx { locks, body, .. } => {
                    let mut now_held = held.to_vec();
                    for name in locks {
                        let Some(lock) = self.resolve_lock(rows, name) else {
                            out.push(LockEvent { kind: LockEventKind::Unresolved(name.clone()), via: String::new(), loc: st.loc });
                            continue;
                        };
                        // A row of a type whose whole table is already locked is already held.
                        if now_held.iter().any(|h| h.res == lock.res && h.row.is_none()) || now_held.contains(&lock) {
                            continue;
                        }
                        // Rows of one type listed in a single `locks(...)` are acquired in key
                        // order; only a row (or the table) taken while an enclosing tx holds
                        // another row of that type is acquired in caller-chosen order.
                        if held.iter().any(|h| h.res == lock.res && h.row != lock.row) {
                            out.push(LockEvent { kind: LockEventKind::SameTypeNested(lock.res), via: String::new(), loc: st.loc });
                        }
                        let mut ordered_after: Vec<usize> = Vec::new();
                        for h in &now_held {
                            if h.res != lock.res && !ordered_after.contains(&h.res) {
                                ordered_after.push(h.res);
                                out.push(LockEvent { kind: LockEventKind::Order(h.res, lock.res), via: String::new(), loc: st.loc });
                            }
                        }
                        now_held.push(lock);
                    }
                    self.collect_lock_events(rows, body, &now_held, walk, out);
                }
                StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } if !held.is_empty() => {
                    out.extend(self.callee_lock_events(callee, args, held, walk));
                }
                _ => {
                    for block in nested_blocks(st) {
                        self.collect_lock_events(rows, block, held, walk, out);
                    }
                }
            }
        }
    }

    /// A call made inside a `tx` keeps the caller's locks held while the callee runs, so every
    /// lock the callee (transitively) takes is ordered after them. Held rows passed as
    /// arguments are renamed to the callee's parameter (re-locking the same row is no
    /// conflict); the others get a name no callee variable can have.
    ///
    /// The result depends only on the callee and the renamed held set, so it is memoized:
    /// without that, a chain of actions that each call the next twice is exponential.
    fn callee_lock_events(&self, callee: &str, args: &[Expr], held: &[HeldLock], walk: &mut LockWalk) -> Vec<LockEvent> {
        let Some(callee_act) = self.spec.actions.iter().find(|a| a.name == callee) else { return Vec::new() };
        if walk.call_stack.iter().any(|c| c == callee) {
            // Call cycle: reported as ACTION_CALL_CYCLE; its locks are being followed already.
            walk.cut_by_cycle = true;
            return Vec::new();
        }
        let mut held_in_callee: Vec<HeldLock> = held
            .iter()
            .map(|h| {
                let row = h.row.as_ref().map(|var| {
                    args.iter()
                        .zip(&callee_act.params)
                        .find_map(|(arg, param)| match &arg.kind {
                            ExprKind::Ident { name, .. } if name == var => Some(param._name.clone()),
                            _ => None,
                        })
                        .unwrap_or_else(|| "<caller row>".to_string())
                });
                HeldLock { res: h.res, row }
            })
            .collect();
        held_in_callee.sort();
        held_in_callee.dedup();
        let key = (callee.to_string(), held_in_callee);
        if let Some(events) = walk.memo.get(&key) {
            return events.clone();
        }

        let outer_cut = std::mem::replace(&mut walk.cut_by_cycle, false);
        walk.call_stack.push(callee.to_string());
        let mut raw = Vec::new();
        let cidx = self.spec.actions.iter().position(|a| a.name == callee).unwrap_or_default();
        for stmts in self.summary.branch_stmts_effects_last(cidx) {
            let rows = self.row_var_bindings(&callee_act.params, stmts);
            self.collect_lock_events(&rows, stmts, &key.1, walk, &mut raw);
        }
        walk.call_stack.pop();

        // One witness per edge / nested type is enough for the report and keeps summaries small.
        let mut events: Vec<LockEvent> = Vec::new();
        for mut ev in raw {
            if !events.iter().any(|e| e.kind == ev.kind) {
                ev.via = format!(" -> {}{}", callee, ev.via);
                events.push(ev);
            }
        }
        // A summary cut short by a call cycle depends on the call stack; do not reuse it.
        if !walk.cut_by_cycle {
            walk.memo.insert(key, events.clone());
        }
        walk.cut_by_cycle |= outer_cut;
        events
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

    /// Whether a flow commits writes: in a `tx` of its own, or through a call to an action
    /// that writes (which commits them before it returns).
    fn flow_commits_writes(&self, body: &[Stmt]) -> bool {
        let mut calls_writer = false;
        walk_stmts(body, &mut |st| {
            if let StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } = &st.kind {
                calls_writer |= self.summary.action_named(self.spec, callee).is_some_and(|c| c.commits_writes());
            }
        });
        calls_writer || Self::stmts_have_tx_write(body)
    }

    /// Events the body publishes outside a transaction that writes (`in_writing_tx`: `None`
    /// outside any `tx`, else whether the enclosing top-level `tx` writes): a `spawn` outside
    /// any `tx` or in a `tx` without writes (it commits nothing the event is paired with), and
    /// the events a callee called there publishes that way (see `FlowSummary::loose_spawns`).
    /// A callee called inside a writing `tx` joins it, so its spawns are paired with it.
    fn collect_loose_spawns(&self, stmts: &[Stmt], in_writing_tx: Option<bool>, out: &mut Vec<LooseSpawn>) {
        for st in stmts {
            match &st.kind {
                StmtKind::Spawn { event_name, .. } if in_writing_tx != Some(true) => {
                    out.push(LooseSpawn { event: event_name.clone(), via: None, loc: st.loc })
                }
                StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } if in_writing_tx != Some(true) => {
                    let Some(callee_summary) = self.summary.action_named(self.spec, callee) else { continue };
                    for &e in &callee_summary.loose_spawns {
                        out.push(LooseSpawn { event: self.spec.events[e].name.clone(), via: Some(callee.clone()), loc: st.loc });
                    }
                }
                StmtKind::Tx { body, .. } => {
                    let writing = in_writing_tx.unwrap_or_else(|| self.summary.tx_writes(self.spec, body));
                    self.collect_loose_spawns(body, Some(writing), out);
                }
                _ => {
                    for block in nested_blocks(st) {
                        self.collect_loose_spawns(block, in_writing_tx, out);
                    }
                }
            }
        }
    }

    /// Every commit unit of the flow (one `tx`, or one `delete` outside any `tx`) must not
    /// leave a `ref` field pointing at a row it deletes.
    fn check_dangling_deletes(&mut self, subject: &str, branch: &str, rows: &[(String, usize)], stmts: &[Stmt]) {
        for st in stmts {
            match &st.kind {
                StmtKind::Tx { .. } | StmtKind::Delete { .. } => {
                    // A delete outside any `tx` commits on its own.
                    let unit = self.commit_unit_deletes(rows, std::slice::from_ref(st));
                    self.report_dangling_refs(subject, branch, &unit);
                }
                _ => {
                    for block in nested_blocks(st) {
                        self.check_dangling_deletes(subject, branch, rows, block);
                    }
                }
            }
        }
    }

    /// Reports `ref` fields left dangling by the deletes of one commit unit. A `ref` field of
    /// type `R` pointing at a deleted row is covered only by a cascade in the same unit that
    /// deletes exactly the `R` rows pointing at that row (`for c in query R by(field == row)
    /// { delete c }`, an unfiltered loop deleting every `R` row, or a call to an action that
    /// cascades for the row passed to it) and runs whenever the delete runs
    /// (`PathPosition::runs_whenever`: not under an `if` or loop the delete is not under, and
    /// not skippable by a `return` after the delete). Deleting some other `R` row covers
    /// nothing.
    fn report_dangling_refs(&mut self, subject: &str, branch: &str, unit: &CommitUnitDeletes) {
        for site in &unit.deletes {
            let del_name = self.spec.resources[site.res].name.clone();
            let mut dangling: Vec<(String, String)> = Vec::new();
            for (other_idx, other_r) in self.spec.resources.iter().enumerate() {
                for (fidx, f) in other_r.fields.iter().enumerate() {
                    if !matches!(f.ty, ValueType::Resource { res_idx: Some(ri), .. } if ri == site.res) {
                        continue;
                    }
                    let covered = unit.cascades.iter().any(|c| {
                        c.at.runs_whenever(&site.at)
                            && c.referencing == other_idx
                            && match &c.target {
                                None => true,
                                Some(target) => c.field == fidx && site.row.as_ref() == Some(target),
                            }
                    });
                    if !covered {
                        dangling.push((other_r.name.clone(), f.name.clone()));
                    }
                }
            }
            for (other_name, fname) in dangling {
                let fix = if other_name == del_name {
                    format!("Delete or detach the other '{}' rows that point at it in the same `tx`.", other_name)
                } else {
                    format!("Also delete or detach the '{}' rows that point at it in the same `tx`.", other_name)
                };
                self.report(
                    "DANGLING_REFERENCE",
                    subject,
                    Some(branch),
                    site.loc,
                    &format!(
                        "Deleting '{}' can leave dangling reference '{}.{}'. {}",
                        del_name, other_name, fname, fix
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

    /// Every `delete` and cascade (`SpecSummary::cascade_sites`) of one commit unit, with
    /// their positions in it.
    fn commit_unit_deletes(&self, rows: &[(String, usize)], unit: &[Stmt]) -> CommitUnitDeletes {
        let mut deletes = Vec::new();
        summary::walk_positions(unit, &mut |st, at| {
            let StmtKind::Delete { target_name, by_key } = &st.kind else { return };
            let (res, row) = if by_key.is_some() {
                (self.spec.resources.iter().position(|r| r.name == *target_name), None)
            } else {
                (Self::row_var_res(rows, target_name), Some(target_name.clone()))
            };
            if let Some(res) = res {
                deletes.push(DeleteSite { res, row, loc: st.loc, at: at.clone() });
            }
        });
        CommitUnitDeletes { deletes, cascades: self.summary.cascade_sites(self.spec, unit) }
    }

    /* ---- Check 9: Operational Reliability (Timeout Budgets, Retry Storms, N+1 Loops) ---- */

    fn verify_operational_checks(&mut self) {
        // 9a. Timeout budget inversion (`caller.timeout_ms <= critical_path_ms`)
        for aidx in 0..self.spec.actions.len() {
            if self.out_of_time() {
                return;
            }
            let act_name = self.spec.actions[aidx].name.clone();
            let act_loc = self.spec.actions[aidx].loc;
            let Some(caller_to) = self.spec.actions[aidx].timeout_ms else {
                continue;
            };
            let branches = self.spec.actions[aidx].branches.clone();
            let summary = std::rc::Rc::clone(&self.summary);
            for (br, stmts) in branches.iter().zip(summary.branch_stmts(aidx)) {
                if stmts.is_empty() {
                    continue;
                }
                // Through callees without a timeout of their own, which wait for their callees;
                // header calls included.
                let summary::CriticalPath { ms: crit_ms, chain } = summary::body_critical_path_of(self.spec, &summary, stmts);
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
            if self.out_of_time() {
                return;
            }
            let act_name = self.spec.actions[aidx].name.clone();
            let branches = self.spec.actions[aidx].branches.clone();
            for br in &branches {
                let bl = format!("on {}", br.category.as_str());
                self.check_n_plus_one(&act_name, &bl, &br.body, None);
            }
        }
        for eidx in 0..self.spec.events.len() {
            if self.out_of_time() {
                return;
            }
            let ev_name = self.spec.events[eidx].name.clone();
            let handlers = self.spec.events[eidx].handlers.clone();
            for h in &handlers {
                let bl = format!("on {}", h.state_name);
                self.check_n_plus_one(&ev_name, &bl, &h.body, None);
            }
        }
    }

    fn collect_call_retries(caller: &str, stmts: &[Stmt], out: &mut Vec<(String, String, u32, SrcLoc)>) {
        walk_stmts(stmts, &mut |st| {
            if let StmtKind::Call { callee, retries, .. } | StmtKind::LetCall { callee, retries, .. } = &st.kind {
                out.push((caller.to_string(), callee.clone(), *retries, st.loc));
            }
        });
    }

    fn report_n_plus_one_query(&mut self, subject: &str, branch: &str, loc: SrcLoc, res_name: &str, loop_res: &str) {
        self.report(
            "N_PLUS_ONE_LOOP",
            subject,
            Some(branch),
            loc,
            &format!(
                "N+1 DB query bottleneck: querying '{}' inside `for ... in query {}`. Use a batch query or join.",
                res_name, loop_res
            ),
            Some(format!(
                "{{\"loop_resource\":{},\"inner_op\":\"query\",\"target\":{}}}",
                json_escape_str(loop_res),
                json_escape_str(res_name)
            )),
        );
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
                    // A nested loop runs its query once per row of the outer loop.
                    if let Some(lres) = in_loop_res {
                        self.report_n_plus_one_query(subject, branch, st.loc, res_name, lres);
                    }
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
                        self.report_n_plus_one_query(subject, branch, st.loc, res_name, lres);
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
            if self.out_of_time() {
                return;
            }
            let act = &self.spec.actions[aidx];
            let owner_sys = act.system_idx;
            // Every `on Ok` branch (`on Ok("quick")`, `on Ok("full")`, ...) is a success path.
            let summary = std::rc::Rc::clone(&self.summary);
            let branch_stmts: Vec<&[Stmt]> = summary.branch_stmts(aidx).collect();
            for (ok_br, ok_stmts) in act.branches.iter().zip(&branch_stmts).filter(|(b, _)| b.category == ErrorCategory::Ok) {
                let Some(remote_callee) = self.find_cross_call_after_tx_write(ok_stmts, owner_sys) else { continue };
                let written = self.success_path_writes(ok_stmts);
                let has_compensation = act.branches.iter().zip(&branch_stmts).any(|(b, stmts)| {
                    matches!(b.category, ErrorCategory::Timeout | ErrorCategory::Fault(_))
                        && self.compensates(&act.params, stmts, &written)
                });
                if !has_compensation {
                    let act_name = act.name.clone();
                    let act_loc = act.loc;
                    let success = Self::branch_label(ok_br);
                    self.report(
                        "UNCOMPENSATED_PARTIAL_FAILURE",
                        &act_name,
                        Some("on Timeout"),
                        act_loc,
                        &format!(
                            "Saga hazard: '{}' ({}) commits a local mutation before calling external '{}', but neither `on Timeout` nor any fault branch compensates it (writes a row the success path wrote, passes one to a call or spawn, removes rows of a type it created, or spawns a recovery event).",
                            act_name, success, remote_callee
                        ),
                        Some(format!(
                            "{{\"action\":{},\"success_branch\":{},\"downstream_call\":{},\"missing\":\"compensation or recovery spawn on Timeout / fault branch\"}}",
                            json_escape_str(&act_name),
                            json_escape_str(&success),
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
        for aidx in 0..self.spec.actions.len() {
            if self.out_of_time() {
                return;
            }
            let act_name = self.spec.actions[aidx].name.clone();
            let params = self.spec.actions[aidx].params.clone();
            let branches = self.spec.actions[aidx].branches.clone();
            for br in &branches {
                let bl = format!("on {}", br.category.as_str());
                self.check_pii_egress(&act_name, &bl, &params, &br.body);
            }
        }
        for eidx in 0..self.spec.events.len() {
            if self.out_of_time() {
                return;
            }
            let ev_name = self.spec.events[eidx].name.clone();
            let params = self.spec.events[eidx].params.clone();
            let handlers = self.spec.events[eidx].handlers.clone();
            for h in &handlers {
                let bl = format!("on {}", h.state_name);
                self.check_pii_egress(&ev_name, &bl, &params, &h.body);
            }
        }
    }

    fn find_cross_call_after_tx_write(&self, stmts: &[Stmt], owner_sys: Option<usize>) -> Option<String> {
        let mut seen_tx_write = false;
        self.find_cross_call_after(stmts, owner_sys, &mut seen_tx_write)
    }

    /// Program-order scan: the first strict cross-system call made after a committed tx write,
    /// directly or inside a (non-best-effort) callee, as a call path (`Core.Forward -> Rail.Send`).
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
                        if let Some(path) = self.reaches_cross_system_call(callee, owner_sys, true, &mut Vec::new()) {
                            return Some(path);
                        }
                    }
                    // A callee that writes commits its writes (in its own `tx` or the caller's)
                    // by the time it returns: a local commit like a `tx` of the flow.
                    if self.summary.action_named(self.spec, callee).is_some_and(|c| c.commits_writes()) {
                        *seen_tx_write = true;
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
                StmtKind::ForQuery { body, .. } => {
                    // The body runs once per row: a call early in the body comes after the
                    // commits the previous iteration made. So when the first pass commits,
                    // scan the body again as a later iteration (only then: nested loops would
                    // otherwise rescan exponentially).
                    let committed_before = *seen_tx_write;
                    if let Some(c) = self.find_cross_call_after(body, owner_sys, seen_tx_write) {
                        return Some(c);
                    }
                    if !committed_before && *seen_tx_write {
                        if let Some(c) = self.find_cross_call_after(body, owner_sys, seen_tx_write) {
                            return Some(c);
                        }
                    }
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

    /// Whether calling `callee` from a flow of `owner_sys` reaches an action of another
    /// system, directly or through the callee's own calls, as a call path. With
    /// `strict_only`, best-effort actions and calls (whose failure the caller ignores) do not
    /// count.
    fn reaches_cross_system_call(&self, callee: &str, owner_sys: Option<usize>, strict_only: bool, visited: &mut Vec<String>) -> Option<String> {
        let tidx = self.spec.actions.iter().position(|a| a.name == callee)?;
        let target = &self.spec.actions[tidx];
        if (strict_only && target.best_effort) || visited.iter().any(|v| v == callee) {
            return None;
        }
        if owner_sys.is_some() && target.system_idx.is_some() && owner_sys != target.system_idx {
            return Some(callee.to_string());
        }
        visited.push(callee.to_string());
        let mut found = None;
        for stmts in self.summary.branch_stmts(tidx) {
            walk_stmts(stmts, &mut |st| {
                if found.is_some() {
                    return;
                }
                if let StmtKind::Call { callee: inner, best_effort, .. } | StmtKind::LetCall { callee: inner, best_effort, .. } = &st.kind {
                    if !(strict_only && *best_effort) {
                        found = self.reaches_cross_system_call(inner, owner_sys, strict_only, visited).map(|path| format!("{} -> {}", callee, path));
                    }
                }
            });
        }
        found
    }

    /// What a success path commits that a failure branch could compensate: the row variables
    /// it assigns, deletes or passes to a call that writes them, and the types it creates
    /// (or upserts) rows of.
    fn success_path_writes(&self, stmts: &[Stmt]) -> SuccessWrites {
        let mut written = SuccessWrites::default();
        let resource_named = |name: &str| self.spec.resources.iter().position(|r| r.name == name);
        walk_stmts(stmts, &mut |st| match &st.kind {
            StmtKind::Assign { target_name, .. } | StmtKind::Delete { target_name, by_key: None } => {
                push_unique(&mut written.rows, target_name.clone());
            }
            StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                for (i, arg) in args.iter().enumerate() {
                    let ExprKind::Ident { name, .. } = &arg.kind else { continue };
                    let writes_param = self
                        .summary
                        .action_named(self.spec, callee)
                        .is_some_and(|c| c.writes.iter().any(|(row, _)| *row == summary::RowRef::Param(i)));
                    if writes_param {
                        push_unique(&mut written.rows, name.clone());
                    }
                }
            }
            StmtKind::Create { res_name, .. } | StmtKind::Upsert { res_name, .. } => {
                if let Some(t) = resource_named(res_name) {
                    push_unique(&mut written.created_types, t);
                }
            }
            _ => {}
        });
        written
    }

    /// A failure branch compensates a partial commit when it writes one of the rows the success
    /// path wrote, passes one of them to a call or spawn, deletes or writes rows of a type the
    /// success path created (`delete Hold by(n)`, directly or in a callee), or spawns an event
    /// (header or body; a spawned event is trusted to reconcile). Unrelated writes or calls do
    /// not count.
    fn compensates(&self, params: &[ParamDecl], branch: &[Stmt], written: &SuccessWrites) -> bool {
        let rows = self.row_var_bindings(params, branch);
        let of_created_type = |ridx: Option<usize>| ridx.is_some_and(|t| written.created_types.contains(&t));
        let names_written_row = |args: &[Expr]| args.iter().any(|a| written.rows.iter().any(|r| Self::expr_mentions_ident(a, r)));
        let mut found = false;
        walk_stmts(branch, &mut |st| {
            found |= match &st.kind {
                StmtKind::Assign { target_name, .. } | StmtKind::Delete { target_name, by_key: None } => {
                    written.rows.contains(target_name) || of_created_type(Self::row_var_res(&rows, target_name))
                }
                StmtKind::Delete { target_name, by_key: Some(_) } => {
                    of_created_type(self.spec.resources.iter().position(|r| r.name == *target_name))
                }
                StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                    names_written_row(args)
                        || self.summary.action_named(self.spec, callee).is_some_and(|c| {
                            let callee_params = self.spec.actions.iter().find(|a| a.name == *callee).map_or(&[][..], |a| &a.params[..]);
                            c.writes.iter().any(|&(row, _)| of_created_type(summary::row_type(self.spec, callee_params, row)))
                        })
                }
                StmtKind::Spawn { .. } => true,
                _ => false,
            }
        });
        found
    }

    /// `PII_EGRESS`: a `pii` field value passed to an action or event of an external system,
    /// directly or through internal actions/events that forward the argument (see
    /// `SpecSummary::egress_path`).
    fn check_pii_egress(&mut self, subject: &str, branch: &str, params: &[ParamDecl], stmts: &[Stmt]) {
        let summary = std::rc::Rc::clone(&self.summary);
        let mut sites: Vec<(&str, &[Expr], Option<usize>, summary::Flow, &[ParamDecl])> = Vec::new();
        walk_stmts(stmts, &mut |st| match &st.kind {
            StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                if let Some(i) = self.spec.actions.iter().position(|a| a.name == *callee) {
                    let act = &self.spec.actions[i];
                    sites.push((callee, args, act.system_idx, summary::Flow::Action(i), &act.params));
                }
            }
            StmtKind::Spawn { event_name, args, .. } => {
                if let Some(i) = self.spec.events.iter().position(|e| e.name == *event_name) {
                    let ev = &self.spec.events[i];
                    sites.push((event_name, args, ev.system_idx, summary::Flow::Event(i), &ev.params));
                }
            }
            _ => {}
        });
        for (target, args, system, target_flow, target_params) in sites {
            let external = system.is_some_and(|s| summary::is_external_system(self.spec, s));
            for (i, arg) in args.iter().enumerate() {
                let sink = if external {
                    target.to_string()
                } else {
                    match summary.egress_path(self.spec, target_flow, i) {
                        Some(path) => format!("{} -> {}", target, path),
                        None => continue,
                    }
                };
                // A whole row (or the row a `ref` field points at) handed to an external
                // system's row parameter exposes every field of it, its `pii` ones included.
                // Through an internal action the row is only reported where it reaches the
                // external system: the internal one may pass on just its non-`pii` fields.
                let passes_row = external && target_params.get(i).is_some_and(|p| matches!(p.ty, ValueType::Resource { .. }));
                let (rname, fname, what) = match self.find_pii_in_expr(arg, params) {
                    Some((rname, fname)) => {
                        let what = format!("sensitive field '{}.{}'", rname, fname);
                        (rname, fname, what)
                    }
                    None => match passes_row.then(|| self.pii_fields_of_row(arg)).flatten() {
                        Some((rname, fname)) => {
                            let what = format!("a whole '{}' row (with pii field(s) '{}')", rname, fname);
                            (rname, fname, what)
                        }
                        None => continue,
                    },
                };
                let via = if external { String::new() } else { format!(" through '{}'", sink) };
                let external_target = sink.rsplit(" -> ").next().unwrap_or(target).to_string();
                let kind = if self.spec.events.iter().any(|e| e.name == external_target) { "event" } else { "action" };
                self.report(
                    "PII_EGRESS",
                    subject,
                    Some(branch),
                    arg.loc,
                    &format!("PII egress violation: {} is passed to external system {} '{}'{}.", what, kind, external_target, via),
                    Some(format!(
                        "{{\"resource\":{},\"pii_field\":{},\"external_callee\":{},\"path\":{}}}",
                        json_escape_str(&rname),
                        json_escape_str(&fname),
                        json_escape_str(&external_target),
                        json_escape_str(&sink)
                    )),
                );
            }
        }
    }

    /// `(resource, its pii fields joined by ", ")` when `arg` denotes a row of a resource with
    /// `pii` fields.
    fn pii_fields_of_row(&self, arg: &Expr) -> Option<(String, String)> {
        let ValueType::Resource { res_idx: Some(ridx), .. } = arg.ty else { return None };
        let res = &self.spec.resources[ridx];
        let pii: Vec<&str> = res.fields.iter().filter(|f| f.is_pii).map(|f| f.name.as_str()).collect();
        (!pii.is_empty()).then(|| (res.name.clone(), pii.join(", ")))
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
        let (staff_gidx, internal_gidx) = self.deputy_trusted_groups();
        // Computed on first use: specs without guarded effectful actions pay nothing.
        let mut flow_effects: Option<DeputyFlows> = None;
        for aidx in 0..self.spec.actions.len() {
            if self.out_of_time() {
                return;
            }
            let act_name = self.spec.actions[aidx].name.clone();
            let act_loc = self.spec.actions[aidx].loc;
            let params = self.spec.actions[aidx].params.clone();
            let perms_for_act: Vec<usize> = (0..self.spec.permissions.len())
                .filter(|&i| self.spec.permissions[i].action_idx == Some(aidx))
                .collect();
            let has_effects = self.summary.branch_stmts(aidx).any(|stmts| !stmts.is_empty()) || self.summary.actions[aidx].has_effects();
            if perms_for_act.is_empty() || !has_effects {
                continue;
            }
            let flows = match &flow_effects {
                Some(f) => f,
                None => flow_effects.insert(self.deputy_flow_effects()),
            };
            let own_writes = self.classify_row_writes(FlowOwner::Action(aidx), true);
            let writes = self.arg_writes(aidx, &own_writes, flows);
            let key_selected = self.key_selected_debits(aidx, &own_writes, flows);
            self.report_key_selected_debits(aidx, &params, &perms_for_act, &key_selected, staff_gidx, internal_gidx);

            // Resource types in order of first appearance among the written or passed rows.
            let mut types: Vec<usize> = Vec::new();
            for (row, _) in &writes {
                if let Some(t) = self.arg_row_type(&params, *row) {
                    if !types.contains(&t) {
                        types.push(t);
                    }
                }
            }
            for ridx in types {
                if !self.resource_has_ownership(ridx) {
                    continue;
                }
                let rname = self.spec.resources[ridx].name.clone();
                let typed: Vec<(ArgRow, ArgWrite)> =
                    writes.iter().copied().filter(|(row, _)| self.arg_row_type(&params, *row) == Some(ridx)).collect();
                let debited: Vec<ArgRow> = typed.iter().filter(|(_, w)| *w == ArgWrite::Debit).map(|(r, _)| *r).collect();
                let written: Vec<ArgRow> = typed.iter().filter(|(_, w)| *w != ArgWrite::None).map(|(r, _)| *r).collect();
                // Each entry is one requirement: the actor must have authority over some row in it.
                let requirements: Vec<Vec<ArgRow>> = if !debited.is_empty() {
                    debited.iter().map(|&r| vec![r]).collect()
                } else if !written.is_empty() {
                    vec![written]
                } else {
                    vec![typed.iter().map(|(r, _)| *r).filter(|r| matches!(r, ArgRow::Param(_))).collect()]
                };

                let mut exposed_args: Vec<String> = Vec::new();
                let mut undecided = false;
                for unowned in &requirements {
                    match self.unrelated_actor_permitted_any_aliasing(aidx, &params, &perms_for_act, ridx, unowned, staff_gidx, internal_gidx) {
                        SatResult::Sat(_) => exposed_args.extend(unowned.iter().map(|&r| self.arg_row_name(&params, r))),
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
                            json_escape_str(&rname)
                        )),
                    );
                } else if undecided {
                    self.report_inconclusive(&act_name, None, act_loc, "confused-deputy");
                }
            }
        }
    }

    /// The resource type of an argument row.
    fn arg_row_type(&self, params: &[ParamDecl], row: ArgRow) -> Option<usize> {
        let summary_row = match row {
            ArgRow::Param(k) => summary::RowRef::Param(k),
            ArgRow::ParamRef(k, f) => summary::RowRef::ParamRef(k, f),
        };
        summary::row_type(self.spec, params, summary_row)
    }

    /// How an argument row is written in messages: `a`, or `c.acct` for a referenced row.
    fn arg_row_name(&self, params: &[ParamDecl], row: ArgRow) -> String {
        match row {
            ArgRow::Param(k) => params[k]._name.clone(),
            ArgRow::ParamRef(k, f) => {
                let field = self.arg_row_type(params, ArgRow::Param(k)).map(|t| self.spec.resources[t].fields[f].name.clone());
                format!("{}.{}", params[k]._name, field.unwrap_or_default())
            }
        }
    }

    /// Reports key-selected debits (see `key_selected_debits`) of owned resources when some
    /// non-staff, non-internal actor passes the action's permissions.
    fn report_key_selected_debits(
        &mut self,
        action_idx: usize,
        params: &[ParamDecl],
        perms_for_act: &[usize],
        debits: &[(usize, String, SrcLoc)],
        staff_gidx: Option<usize>,
        internal_gidx: Option<usize>,
    ) {
        let act_name = self.spec.actions[action_idx].name.clone();
        let mut reported_types: Vec<usize> = Vec::new();
        for (ridx, row, loc) in debits {
            if reported_types.contains(ridx) || !self.resource_has_ownership(*ridx) {
                continue;
            }
            reported_types.push(*ridx);
            let rname = self.spec.resources[*ridx].name.clone();
            match self.unrelated_actor_permitted_any_aliasing(action_idx, params, perms_for_act, *ridx, &[], staff_gidx, internal_gidx) {
                SatResult::Sat(_) => self.report(
                    "CONFUSED_DEPUTY",
                    &act_name,
                    None,
                    *loc,
                    &format!(
                        "Confused-deputy risk: a non-staff actor can make '{}' debit '{}' rows it selects by value ('{}'). Permissions only relate the actor to parameter rows; take the row as a parameter and require authority over it in the permission.",
                        act_name, rname, row
                    ),
                    Some(format!(
                        "{{\"action\":{},\"row\":{},\"resource\":{},\"issue\":\"row selected by caller-supplied value, no authority check\"}}",
                        json_escape_str(&act_name),
                        json_escape_str(row),
                        json_escape_str(&rname)
                    )),
                ),
                SatResult::Unknown => self.report_inconclusive(&act_name, None, *loc, "confused-deputy"),
                SatResult::Unsat => {}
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

    /// How each argument row of the action is written: its resource parameters (written
    /// directly, classified under the action's permissions, or by the calls and spawns they
    /// are passed to) and the rows their `ref` fields point at (written by calls and spawns
    /// they are passed to as `c.acct`). Every resource parameter is listed, written or not.
    /// The action's own writes are taken only from `own_writes`: its permission-free
    /// classification (in `flows`, for its callers) would turn a credit the permission proves
    /// back into a debit.
    fn arg_writes(&self, action_idx: usize, own_writes: &[RowWrite], flows: &DeputyFlows) -> Vec<(ArgRow, ArgWrite)> {
        let act = &self.spec.actions[action_idx];
        let mut writes: Vec<(ArgRow, ArgWrite)> = (0..act.params.len())
            .filter(|&k| matches!(act.params[k].ty, ValueType::Resource { res_idx: Some(_), .. }))
            .map(|k| (ArgRow::Param(k), ArgWrite::None))
            .collect();
        for w in own_writes {
            if let Some(k) = act.params.iter().position(|p| p._name == w.row) {
                join_arg_write(&mut writes, ArgRow::Param(k), w.write);
            }
        }
        for &(row, w) in &flows.of(FlowOwner::Action(action_idx)).via_calls {
            join_arg_write(&mut writes, row, w);
        }
        writes
    }

    /// Debits of rows the caller selects by value rather than passing as a parameter: rows bound
    /// by `query`, `for ... in query` or `let x = call` (written directly or passed to a callee
    /// that debits them), `delete Res by(key)`, rows a callee or spawned event selects itself
    /// and debits, and rows referenced from such rows. A permission can only relate the actor
    /// to parameter rows, so nothing establishes the actor's authority over these.
    fn key_selected_debits(&self, action_idx: usize, own_writes: &[RowWrite], flows: &DeputyFlows) -> Vec<(usize, String, SrcLoc)> {
        let resource_named = |name: &str| self.spec.resources.iter().position(|r| r.name == name);
        let mut selected: Vec<(String, usize)> = Vec::new();
        for stmts in self.summary.branch_stmts(action_idx) {
            selected.extend(self.selected_row_bindings(stmts));
        }
        let mut debits = Vec::new();
        for w in own_writes.iter().filter(|w| w.write == ArgWrite::Debit) {
            if let Some(&(_, ridx)) = selected.iter().find(|(v, _)| *v == w.row) {
                debits.push((ridx, w.row.clone(), w.loc));
            } else if let Some(res) = w.row.strip_suffix(" by(key)") {
                debits.extend(resource_named(res).map(|ridx| (ridx, w.row.clone(), w.loc)));
            }
        }
        for site in self.deputy_call_sites(FlowOwner::Action(action_idx)) {
            for (ridx, what) in flows.selected_debits_at(self, &site) {
                debits.push((ridx, what, site.loc));
            }
        }
        debits
    }

    /// `(variable, resource)` for rows a body selects by value: `query`, `for ... in query` and
    /// resource-returning `let x = call`.
    fn selected_row_bindings(&self, body: &[Stmt]) -> Vec<(String, usize)> {
        let resource_named = |name: &str| self.spec.resources.iter().position(|r| r.name == name);
        let mut selected = Vec::new();
        walk_stmts(body, &mut |st| {
            let bound = match &st.kind {
                StmtKind::Query { var_name: Some(v), res_name, .. } | StmtKind::ForQuery { var_name: v, res_name, .. } => {
                    resource_named(res_name).map(|r| (v.clone(), r))
                }
                StmtKind::LetCall { var_name, callee, .. } => {
                    match self.spec.actions.iter().find(|a| a.name == *callee).and_then(|a| a.return_type.as_ref()) {
                        Some(ValueType::Resource { res_idx: Some(r), .. }) => Some((var_name.clone(), *r)),
                        _ => None,
                    }
                }
                _ => None,
            };
            selected.extend(bound);
        });
        selected
    }

    /// Every `call` and `spawn` the flow makes, header-only ones included (without arguments).
    fn deputy_call_sites(&self, owner: FlowOwner) -> Vec<DeputyCallSite> {
        let params = self.owner_params(owner);
        let summary = &self.summary;
        let mut sites = Vec::new();
        for body in Self::owner_bodies(&summary, owner) {
            let selected = self.selected_row_bindings(body);
            walk_stmts(body, &mut |st| {
                let (target, args) = match &st.kind {
                    StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                        match self.spec.actions.iter().position(|a| a.name == *callee) {
                            Some(t) => (FlowOwner::Action(t), args),
                            None => return,
                        }
                    }
                    StmtKind::Spawn { event_name, args, .. } => match self.spec.events.iter().position(|e| e.name == *event_name) {
                        Some(t) => (FlowOwner::Event(t), args),
                        None => return,
                    },
                    _ => return,
                };
                let mut args: Vec<DeputyArg> = args.iter().map(|arg| self.deputy_arg(params, &selected, arg)).collect();
                self.fill_missing_deputy_args(target, &mut args);
                sites.push(DeputyCallSite { target, args, loc: st.loc });
            });
        }
        sites
    }

    /// Completes the arguments of a call or spawn that passes fewer than the target takes:
    /// a header `calls X` / `spawns X` (README "Header Calls and Spawns") runs on any rows, so
    /// each missing row argument is a row of the parameter's type the caller did not name,
    /// i.e. selected by value (like `summary::BodyScanner::map_row` does). Dropping them
    /// would hide what the target debits.
    fn fill_missing_deputy_args(&self, target: FlowOwner, args: &mut Vec<DeputyArg>) {
        let (target_name, target_params) = match target {
            FlowOwner::Action(a) => (&self.spec.actions[a].name, &self.spec.actions[a].params),
            FlowOwner::Event(e) => (&self.spec.events[e].name, &self.spec.events[e].params),
        };
        for param in target_params.iter().skip(args.len()) {
            args.push(match param.ty {
                ValueType::Resource { res_idx: Some(t), .. } => {
                    DeputyArg::Selected(t, format!("any row as {}.{} (no argument passed)", target_name, param._name))
                }
                _ => DeputyArg::Other,
            });
        }
    }

    /// What an argument expression passes, for the confused-deputy summaries.
    fn deputy_arg(&self, params: &[ParamDecl], selected: &[(String, usize)], arg: &Expr) -> DeputyArg {
        let row_param = |name: &str| {
            params
                .iter()
                .position(|p| p._name == name && matches!(p.ty, ValueType::Resource { res_idx: Some(_), .. }))
        };
        match &arg.kind {
            ExprKind::Ident { name, .. } => {
                if let Some(k) = row_param(name) {
                    DeputyArg::Row(ArgRow::Param(k))
                } else if let Some(&(_, t)) = selected.iter().find(|(v, _)| v == name) {
                    DeputyArg::Selected(t, name.clone())
                } else {
                    DeputyArg::Other
                }
            }
            ExprKind::Field { target, field, field_idx: Some(fidx), res_idx: Some(ridx), .. } => {
                let Some(referenced) = summary_ref_target(self.spec, *ridx, *fidx) else { return DeputyArg::Other };
                match &target.kind {
                    ExprKind::Ident { name, .. } if row_param(name).is_some() => DeputyArg::Row(ArgRow::ParamRef(row_param(name).unwrap_or(0), *fidx)),
                    ExprKind::Ident { name, .. } => DeputyArg::Selected(referenced, format!("{}.{}", name, field)),
                    _ => DeputyArg::Selected(referenced, format!("{}", field)),
                }
            }
            _ => DeputyArg::Other,
        }
    }

    /// Argument writes and selected-row debits of every action and event, without
    /// permissions (a callee's writes are made on behalf of whoever called it), propagated
    /// through calls and spawns to a fixpoint (results only grow, so cycles terminate).
    fn deputy_flow_effects(&mut self) -> DeputyFlows {
        let owners: Vec<FlowOwner> = (0..self.spec.actions.len())
            .map(FlowOwner::Action)
            .chain((0..self.spec.events.len()).map(FlowOwner::Event))
            .collect();
        let mut flows = DeputyFlows { action_count: self.spec.actions.len(), flows: Vec::with_capacity(owners.len()) };
        let mut sites = Vec::with_capacity(owners.len());
        for &owner in &owners {
            let params = self.owner_params(owner);
            let summary = std::rc::Rc::clone(&self.summary);
            let mut own = DeputyFlow::default();
            let mut selected = Vec::new();
            for body in Self::owner_bodies(&summary, owner) {
                selected.extend(self.selected_row_bindings(body));
            }
            for w in self.classify_row_writes(owner, false) {
                if let Some(k) = params.iter().position(|p| p._name == w.row) {
                    join_arg_write(&mut own.args, ArgRow::Param(k), w.write);
                } else if w.write == ArgWrite::Debit {
                    let selected_type = selected
                        .iter()
                        .find(|(v, _)| *v == w.row)
                        .map(|&(_, t)| t)
                        .or_else(|| w.row.strip_suffix(" by(key)").and_then(|r| self.spec.resources.iter().position(|res| res.name == r)));
                    if let Some(t) = selected_type {
                        if !own.selected_debits.contains(&t) {
                            own.selected_debits.push(t);
                        }
                    }
                }
            }
            flows.flows.push(own);
            sites.push(self.deputy_call_sites(owner));
        }
        loop {
            let mut changed = false;
            for (i, owner_sites) in sites.iter().enumerate() {
                for site in owner_sites {
                    let target = flows.of(site.target).clone();
                    let flow = &mut flows.flows[i];
                    for &(row, w) in &target.args {
                        let passed = match row {
                            ArgRow::Param(p) => site.args.get(p).cloned(),
                            ArgRow::ParamRef(p, f) => match site.args.get(p) {
                                Some(DeputyArg::Row(ArgRow::Param(k))) => Some(DeputyArg::Row(ArgRow::ParamRef(*k, f))),
                                Some(DeputyArg::Row(ArgRow::ParamRef(..)) | DeputyArg::Selected(..)) => {
                                    let referenced = self.arg_row_type(self.owner_params(site.target), row);
                                    referenced.map(|t| DeputyArg::Selected(t, String::new()))
                                }
                                _ => None,
                            },
                        };
                        match passed {
                            Some(DeputyArg::Row(arg_row)) => {
                                join_arg_write(&mut flow.via_calls, arg_row, w);
                                changed |= join_arg_write(&mut flow.args, arg_row, w);
                            }
                            Some(DeputyArg::Selected(t, _)) if w == ArgWrite::Debit && !flow.selected_debits.contains(&t) => {
                                flow.selected_debits.push(t);
                                changed = true;
                            }
                            _ => {}
                        }
                    }
                    for &t in &target.selected_debits {
                        if !flow.selected_debits.contains(&t) {
                            flow.selected_debits.push(t);
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                return flows;
            }
        }
    }

    /// Classifies every row write in the flow's bodies. `x.f = v` is a credit only when
    /// `v >= x.f` is provable from the rules, the conditions that dominate the write (assumes
    /// before it and enclosing `if` guards) and, with `with_permission`, the action's
    /// permissions; anything else, including an undecided proof, a state change or a delete,
    /// is a debit. Conditions or values that read a field the path already wrote are not
    /// evaluated on the pre-state: such conditions are dropped and such values are debits.
    ///
    /// Row parameters take concrete rows, one run per aliasing (symbolic rows make these
    /// queries slow); a write is a credit only if it is one under every aliasing. Most
    /// queries are skipped (see `WriteMemo`): a write's result is settled once one aliasing
    /// shows a debit, and only the rows its query reads distinguish two aliasings.
    fn classify_row_writes(&mut self, owner: FlowOwner, with_permission: bool) -> Vec<RowWrite> {
        if !with_permission {
            if let Some(writes) = self.permission_free_writes.get(&owner) {
                return writes.clone();
            }
        }
        let params = self.owner_params(owner);
        // Only `x.f = <expression reading x.f>` can be a credit; without one, one run decides.
        let summary = std::rc::Rc::clone(&self.summary);
        let mut has_credit_candidate = false;
        for body in Self::owner_bodies(&summary, owner) {
            walk_stmts(body, &mut |st| {
                if let StmtKind::Assign { target_name, field_name, value } = &st.kind {
                    has_credit_candidate |= Self::expr_reads_field(value, target_name, field_name);
                }
            });
        }
        let runs: Vec<Option<Vec<usize>>> = if has_credit_candidate {
            self.param_row_choices(params, &vec![true; params.len()])
        } else {
            vec![Some(vec![0; params.len()])]
        };
        let permissions = if with_permission { self.owner_permissions(owner) } else { Vec::new() };
        let mut run = ClassifyRun {
            param_rows: None,
            abstract_row_atoms: false,
            debits_conclusive: true,
            permission_params: match owner {
                FlowOwner::Action(aidx) if with_permission => self.params_mentioned_by_permissions(aidx, params.len()),
                _ => vec![false; params.len()],
            },
            fresh_permission: None,
            memo: WriteMemo::default(),
        };
        if with_permission {
            // The permission only adds assumptions: a credit without it is a credit with it.
            let free = self.classify_row_writes(owner, false);
            run.memo.settled = free.iter().map(|w| (w.write == ArgWrite::Credit).then_some(ArgWrite::Credit)).collect();
            // Credits the permission proves without depending on which rows the arguments
            // are (typically `n > 0`): one cheap symbolic run settles them, instead of one
            // run per aliasing.
            if has_credit_candidate && !run.memo.all_settled() {
                run.abstract_row_atoms = true;
                run.debits_conclusive = false;
                run.param_rows = Some(vec![0; params.len()]); // rebound per write (see `classify_assignment`)
                let writes = self.classify_row_writes_at(owner, &permissions, &mut run);
                run.abstract_row_atoms = false;
                run.debits_conclusive = true;
                run.memo.settle_credits(&writes);
            }
        }
        // Credits that hold whichever rows the arguments are, but need what the relaxed run
        // drops (e.g. a permission that reads a row's state): one run with symbolic rows proves
        // them for every aliasing at once, instead of one query per aliasing. Its debits
        // prove nothing (a concrete aliasing also knows which rows are apart, so it keeps more
        // conditions), so they are left to the runs below.
        if runs.len() > 1 && (run.memo.settled.is_empty() || !run.memo.all_settled()) && !self.out_of_time() {
            run.debits_conclusive = false;
            run.param_rows = None;
            let writes = self.classify_row_writes_at(owner, &permissions, &mut run);
            run.debits_conclusive = true;
            run.memo.settle_credits(&writes);
        }
        let mut combined: Option<Vec<RowWrite>> = None;
        for rows in runs {
            if combined.is_some() && (run.memo.all_settled() || self.out_of_time()) {
                break;
            }
            run.param_rows = rows;
            let writes = self.classify_row_writes_at(owner, &permissions, &mut run);
            combined = Some(match combined {
                None => writes,
                Some(mut acc) => {
                    for (a, w) in acc.iter_mut().zip(writes) {
                        a.write = a.write.max(w.write);
                    }
                    acc
                }
            });
        }
        let writes = combined.unwrap_or_default();
        if !with_permission {
            self.permission_free_writes.insert(owner, writes.clone());
        }
        writes
    }

    /// The groups whose members the confused-deputy check trusts: staff (`Staff`, else
    /// `Admin`) and `InternalSystem`.
    fn deputy_trusted_groups(&self) -> (Option<usize>, Option<usize>) {
        let staff = self.spec.groups.iter().position(|g| g.name == "Staff" || g.name == "Admin");
        let internal = self.spec.groups.iter().position(|g| g.name == "InternalSystem");
        (staff, internal)
    }

    /// `actor` (a symbolic actor slot) is not a member of group `gidx`.
    fn actor_outside_group(&self, actor: &LinExpr, gidx: usize) -> BoolExpr {
        let per_slot = (0..self.actor_count).map(|slot| {
            BoolExpr::implies(BoolExpr::eq_lin(actor, &LinExpr::constant(slot as i64)), BoolExpr::not(BoolExpr::Var(self.actor_in_group[gidx][slot])))
        });
        BoolExpr::and(per_slot.collect())
    }

    /// One classification run with row parameter `k` at row `run.param_rows[k]` (symbolic if
    /// `None`), assuming some of `permissions` holds.
    fn classify_row_writes_at(&mut self, owner: FlowOwner, permissions: &[usize], run: &mut ClassifyRun) -> Vec<RowWrite> {
        let params = self.owner_params(owner);
        let summary = std::rc::Rc::clone(&self.summary);
        let bodies = Self::owner_bodies(&summary, owner);

        self.solver.push();
        let mut env = Env::new();
        let actor = self.fresh_actor();
        let mut arg_vals = Vec::with_capacity(params.len());
        for (k, p) in params.iter().enumerate() {
            let val = match (&p.ty, &run.param_rows) {
                (ValueType::Resource { .. }, Some(rows)) => Val::Int(LinExpr::constant(rows[k] as i64)),
                _ => self.fresh_value_of(&p.ty),
            };
            env.push(&p._name, val.clone());
            arg_vals.push(val);
        }
        // A permission is checked when the action starts. Its conjuncts that read row fields
        // are conditions read before the first `tx`, like an `assume` there: they hold only
        // until the flow enters one (see `WritePath::condition_is_stale`), so they are kept
        // apart in `run.fresh_permission`. Conjuncts on parameters (and relations) hold
        // throughout, and so does what a row-reading conjunct says about them (see
        // `eval_lasting_part`).
        run.fresh_permission = None;
        if !permissions.is_empty() {
            // The writes are classified for the deputy check, which is about untrusted callers:
            // a `... or actor in Staff` disjunct must not let staff's unbounded calls turn the
            // other disjuncts' credits into debits.
            let (staff, internal) = self.deputy_trusted_groups();
            for gidx in [staff, internal].into_iter().flatten() {
                let outside = self.actor_outside_group(&actor, gidx);
                self.solver.assert(outside);
            }
            let mut any_lasting = Vec::new();
            let mut any_permission = Vec::new();
            let mut reads_rows = false;
            for &pi in permissions {
                let perm = &self.spec.permissions[pi];
                let mut perm_env = Env::new();
                perm_env.push(&perm.param_names[0], Val::Int(actor.clone()));
                for (k, val) in arg_vals.iter().enumerate() {
                    perm_env.push(&perm.param_names[k + 1], val.clone());
                }
                let mut conjuncts = Vec::new();
                conjuncts_of(&perm.body, &mut conjuncts);
                let mut rx = RowRelaxation::new(&perm.param_names[1..], params);
                let (mut lasting, mut all) = (Vec::new(), Vec::new());
                for conjunct in conjuncts {
                    let holds = if run.abstract_row_atoms {
                        self.eval_relaxed(&mut perm_env, conjunct, &mut rx)
                    } else {
                        self.eval_expr(&mut perm_env, conjunct).into_bool()
                    };
                    let mut reads = Vec::new();
                    collect_field_reads(conjunct, &mut reads);
                    if reads.is_empty() {
                        lasting.push(holds.clone());
                    } else {
                        reads_rows = true;
                        let relaxation = run.abstract_row_atoms.then_some(&mut rx);
                        lasting.push(self.eval_lasting_part(&mut perm_env, conjunct, relaxation));
                    }
                    all.push(holds);
                }
                any_lasting.push(BoolExpr::and(lasting));
                any_permission.push(BoolExpr::and(all));
            }
            self.solver.assert(BoolExpr::or(any_lasting));
            if reads_rows {
                run.fresh_permission = Some(BoolExpr::or(any_permission));
            }
        }
        let mut out = Vec::new();
        for body in bodies {
            let rows = self.row_var_bindings(params, body);
            let mut path = WritePath::default();
            self.classify_block(body, &rows, params, &mut env, &mut path, run, &mut out);
        }
        self.solver.pop();
        out
    }

    /// What permission condition `expr` still says once the rows it reads may have changed
    /// (after the flow's first commit): its atoms that read row fields become unknowns, the
    /// rest is evaluated as usual (under the relaxation `rx` in a relaxed run). So
    /// `(n <= 100) or (src.balance >= 1000 and n > 0)` keeps `n <= 100 or n > 0` instead of
    /// being dropped whole: a disjunct's parameter facts outlive its row reads.
    fn eval_lasting_part(&mut self, env: &mut Env, expr: &Expr, mut rx: Option<&mut RowRelaxation>) -> BoolExpr {
        let mut reads = Vec::new();
        collect_field_reads(expr, &mut reads);
        if reads.is_empty() {
            return match rx {
                Some(rx) => self.eval_relaxed(env, expr, rx),
                None => self.eval_expr(env, expr).into_bool(),
            };
        }
        match &expr.kind {
            ExprKind::Binary { op: op @ (BinaryOp::And | BinaryOp::Or | BinaryOp::Implies), lhs, rhs } => {
                let l = self.eval_lasting_part(env, lhs, rx.as_deref_mut());
                let r = self.eval_lasting_part(env, rhs, rx);
                match op {
                    BinaryOp::And => BoolExpr::and(vec![l, r]),
                    BinaryOp::Or => BoolExpr::or(vec![l, r]),
                    _ => BoolExpr::implies(l, r),
                }
            }
            ExprKind::Unary { op: UnaryOp::Not, operand } => BoolExpr::not(self.eval_lasting_part(env, operand, rx)),
            // An atom reading rows (a comparison, quantifier, ...): unknown now.
            _ => BoolExpr::Var(self.solver.fresh_bool()),
        }
    }

    /// `expr` (boolean) under the unaliased relaxation `rx` (see `RowRelaxation`).
    fn eval_relaxed(&mut self, env: &mut Env, expr: &Expr, rx: &mut RowRelaxation) -> BoolExpr {
        if !rx.mentions_row_arg(expr) {
            return self.eval_expr(env, expr).into_bool();
        }
        match &expr.kind {
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinaryOp::And => BoolExpr::and(vec![self.eval_relaxed(env, lhs, rx), self.eval_relaxed(env, rhs, rx)]),
                BinaryOp::Or => BoolExpr::or(vec![self.eval_relaxed(env, lhs, rx), self.eval_relaxed(env, rhs, rx)]),
                BinaryOp::Implies => BoolExpr::implies(self.eval_relaxed(env, lhs, rx), self.eval_relaxed(env, rhs, rx)),
                BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge | BinaryOp::Eq | BinaryOp::Neq
                    if lhs.ty == rhs.ty && matches!(lhs.ty, ValueType::Int | ValueType::Actor) =>
                {
                    let (l, r) = (self.eval_relaxed_int(env, lhs, rx), self.eval_relaxed_int(env, rhs, rx));
                    match op {
                        BinaryOp::Lt => BoolExpr::lt(&l, &r),
                        BinaryOp::Le => BoolExpr::le(&l, &r),
                        BinaryOp::Gt => BoolExpr::gt(&l, &r),
                        BinaryOp::Ge => BoolExpr::ge(&l, &r),
                        BinaryOp::Eq => BoolExpr::eq_lin(&l, &r),
                        _ => BoolExpr::neq_lin(&l, &r),
                    }
                }
                _ => BoolExpr::Var(self.solver.fresh_bool()),
            },
            ExprKind::Unary { op: UnaryOp::Not, operand } => BoolExpr::not(self.eval_relaxed(env, operand, rx)),
            ExprKind::RelCall { arg0, arg1, rel_idx: Some(rel), .. } => {
                match (self.relaxed_key(env, arg0, rx), self.relaxed_key(env, arg1, rx)) {
                    (Some(k0), Some(k1)) => rx.relation(&mut self.solver, *rel, &k0, &k1),
                    _ => BoolExpr::Var(self.solver.fresh_bool()),
                }
            }
            // State comparisons, row equality, quantifiers, ...: unknown.
            _ => BoolExpr::Var(self.solver.fresh_bool()),
        }
    }

    /// An integer `expr` under the relaxation: `p.f` of a row argument is that argument's own
    /// variable for `f`.
    fn eval_relaxed_int(&mut self, env: &mut Env, expr: &Expr, rx: &mut RowRelaxation) -> LinExpr {
        if !rx.mentions_row_arg(expr) {
            return self.eval_expr(env, expr).into_int();
        }
        match &expr.kind {
            ExprKind::Field { target, field_idx: Some(f), .. } => match rx.row_arg(target) {
                Some(k) => rx.field(&mut self.solver, k, *f),
                None => LinExpr::var(self.solver.fresh_int()),
            },
            ExprKind::Binary { op: BinaryOp::Add, lhs, rhs } => self.eval_relaxed_int(env, lhs, rx).add(&self.eval_relaxed_int(env, rhs, rx)),
            ExprKind::Binary { op: BinaryOp::Sub, lhs, rhs } => self.eval_relaxed_int(env, lhs, rx).sub(&self.eval_relaxed_int(env, rhs, rx)),
            ExprKind::Unary { op: UnaryOp::Neg, operand } => self.eval_relaxed_int(env, operand, rx).neg(),
            _ => LinExpr::var(self.solver.fresh_int()),
        }
    }

    /// What a relation argument denotes under the relaxation: a row argument (`r:k`), the
    /// row its `ref` field points at (`r:k.f`), or a constant (an actor slot); `None` for
    /// anything else.
    fn relaxed_key(&mut self, env: &mut Env, arg: &Expr, rx: &RowRelaxation) -> Option<String> {
        if let Some(k) = rx.row_arg(arg) {
            return Some(format!("r:{}", k));
        }
        if let ExprKind::Field { target, field_idx: Some(f), .. } = &arg.kind {
            if let Some(k) = rx.row_arg(target) {
                return Some(format!("r:{}.{}", k, f));
            }
        }
        if rx.mentions_row_arg(arg) {
            return None;
        }
        let value = self.eval_expr(env, arg).into_int();
        value.terms.is_empty().then(|| format!("c:{}", value.constant))
    }

    /// Actor slot 0's authority over argument row `row` (of resource `ridx`) under the
    /// relaxation, in the same terms `eval_relaxed` gives the permission's atoms (see
    /// `actor_has_authority_over`).
    fn relaxed_authority(&mut self, ridx: usize, row: ArgRow, rx: &mut RowRelaxation) -> BoolExpr {
        let key = match row {
            ArgRow::Param(k) => format!("r:{}", k),
            ArgRow::ParamRef(k, f) => format!("r:{}.{}", k, f),
        };
        let mut grants = Vec::new();
        for (rel_i, rel) in self.spec.relations.iter().enumerate() {
            if rel.left_type == ValueType::Actor && matches!(rel.right_type, ValueType::Resource { res_idx: Some(ri), .. } if ri == ridx) {
                grants.push(rx.relation(&mut self.solver, rel_i, "c:0", &key));
            }
        }
        for (fidx, field) in self.spec.resources[ridx].fields.iter().enumerate() {
            if field.ty != ValueType::Actor {
                continue;
            }
            match row {
                ArgRow::Param(k) => {
                    let owner_actor = format!("r:{}.{}", k, fidx);
                    grants.push(BoolExpr::eq_lin(&rx.field(&mut self.solver, k, fidx), &LinExpr::constant(0)));
                    for (rel_i, rel) in self.spec.relations.iter().enumerate() {
                        if rel.left_type == ValueType::Actor && rel.right_type == ValueType::Actor {
                            grants.push(rx.relation(&mut self.solver, rel_i, "c:0", &owner_actor));
                        }
                    }
                }
                // The referenced row's own fields cannot be named in a permission.
                ArgRow::ParamRef(..) => grants.push(BoolExpr::Var(self.solver.fresh_bool())),
            }
        }
        BoolExpr::or(grants)
    }

    /// The parameters of an action or event.
    fn owner_params(&self, owner: FlowOwner) -> &'a [ParamDecl] {
        match owner {
            FlowOwner::Action(aidx) => &self.spec.actions[aidx].params,
            FlowOwner::Event(eidx) => &self.spec.events[eidx].params,
        }
    }

    /// What an action's branches or an event's handlers run (`summary::BranchEffects`).
    /// (Takes the summary rather than `self`, so callers can keep the bodies across `&mut self`
    /// calls by holding an `Rc` clone of it.)
    fn owner_bodies(summary: &summary::SpecSummary, owner: FlowOwner) -> Vec<&[Stmt]> {
        match owner {
            FlowOwner::Action(aidx) => summary.branch_stmts(aidx).collect(),
            FlowOwner::Event(eidx) => summary.handler_stmts(eidx).collect(),
        }
    }

    /// The permissions of an action (events have none).
    fn owner_permissions(&self, owner: FlowOwner) -> Vec<usize> {
        match owner {
            FlowOwner::Action(aidx) => (0..self.spec.permissions.len()).filter(|&i| self.spec.permissions[i].action_idx == Some(aidx)).collect(),
            FlowOwner::Event(_) => Vec::new(),
        }
    }

    /// Classifies the writes of `stmts` on `path`. Returns whether some path through the
    /// block falls through to the statement after it (`false`: every path ended at a
    /// `return`, so nothing it wrote or assumed carries on).
    #[allow(clippy::too_many_arguments)]
    fn classify_block(
        &mut self,
        stmts: &[Stmt],
        rows: &[(String, usize)],
        params: &[ParamDecl],
        env: &mut Env,
        path: &mut WritePath,
        run: &mut ClassifyRun,
        out: &mut Vec<RowWrite>,
    ) -> bool {
        for st in stmts {
            match &st.kind {
                StmtKind::Assume { cond } => path.assume(cond),
                // The path ends: later statements of the block do not run on it.
                StmtKind::Return { .. } => return false,
                StmtKind::If { cond, then_body, else_body } => {
                    if !self.classify_if(cond, then_body, else_body, rows, params, env, path, run, out) {
                        return false;
                    }
                }
                StmtKind::Assign { target_name, field_name, value } => {
                    let ordinal = out.len();
                    let write = match run.memo.settled_at(ordinal) {
                        Some(write) => write,
                        None => {
                            let write = self.classify_assignment(rows, params, env, path, run, ordinal, target_name, field_name, value);
                            if run.debits_conclusive {
                                run.memo.record(ordinal, write);
                            }
                            write
                        }
                    };
                    out.push(RowWrite { row: target_name.clone(), write, loc: st.loc });
                    path.written.extend(self.cells_written_by(st, rows));
                    path.commit_if_outside_tx();
                }
                StmtKind::Delete { target_name, by_key } => {
                    let row = if by_key.is_some() { format!("{} by(key)", target_name) } else { target_name.clone() };
                    run.memo.record(out.len(), ArgWrite::Debit);
                    out.push(RowWrite { row, write: ArgWrite::Debit, loc: st.loc });
                    path.written.extend(self.cells_written_by(st, rows));
                    path.commit_if_outside_tx();
                }
                StmtKind::LetCall { var_name, callee, .. } => {
                    path.written.extend(self.cells_written_by(st, rows));
                    let returns = self.spec.actions.iter().find(|a| a.name == *callee).and_then(|a| a.return_type.clone());
                    let val = self.fresh_value_of(&returns.unwrap_or(ValueType::Int));
                    env.push(var_name, val);
                    if path.tx_depth == 0 && self.callee_commits(callee) {
                        path.start_new_epoch();
                    }
                }
                // Conditions on what the callee writes no longer hold, and values reading it
                // are not the pre-state's. A callee that commits (outside a `tx`, where it does
                // not join one) is a commit point of this flow too.
                StmtKind::Call { callee, .. } => {
                    path.written.extend(self.cells_written_by(st, rows));
                    if path.tx_depth == 0 && self.callee_commits(callee) {
                        path.start_new_epoch();
                    }
                }
                // Upserted and created rows are not debits (see README), but an upsert may
                // update any existing row of its type.
                StmtKind::Upsert { var_name, .. } => {
                    path.written.extend(self.cells_written_by(st, rows));
                    if let Some(v) = var_name {
                        let val = self.fresh_row();
                        env.push(v, val);
                    }
                    path.commit_if_outside_tx();
                }
                StmtKind::Create { var_name, .. } => {
                    if let Some(v) = var_name {
                        let val = self.fresh_row();
                        env.push(v, val);
                    }
                    path.commit_if_outside_tx();
                }
                StmtKind::Query { var_name: Some(v), .. } => {
                    let val = self.fresh_row();
                    env.push(v, val);
                }
                StmtKind::ForQuery { var_name, body, .. } => {
                    let val = self.fresh_row();
                    env.push(var_name, val);
                    // From the second iteration on, the body runs after the commits of the
                    // previous one: what the path read before the loop is stale in the body
                    // (over-approximated for the first iteration too).
                    if self.stmts_commit(body, path.tx_depth > 0) {
                        path.start_new_epoch();
                    }
                    // An earlier iteration may already have written what the body writes.
                    let mut loop_path = path.clone();
                    walk_stmts(body, &mut |inner| loop_path.written.extend(self.cells_written_by(inner, rows)));
                    // The loop may run zero times or to its end, so it falls through even if
                    // its body always returns; a returning iteration's writes are over-counted.
                    self.classify_block(body, rows, params, env, &mut loop_path, run, out);
                    path.written = loop_path.written;
                    path.epochs_used = loop_path.epochs_used;
                    // A commit in the body makes what the path read before the loop stale.
                    if loop_path.epoch != path.epoch {
                        path.start_new_epoch();
                    }
                }
                StmtKind::Tx { body, .. } => {
                    let top_level = path.tx_depth == 0;
                    if top_level {
                        path.start_new_epoch();
                    }
                    path.tx_depth += 1;
                    let falls_through = self.classify_block(body, rows, params, env, path, run, out);
                    path.tx_depth -= 1;
                    if !falls_through {
                        return false;
                    }
                    if top_level {
                        path.start_new_epoch();
                    }
                }
                _ => {}
            }
        }
        true
    }

    /// Whether the statements after `call callee` run after a commit: the caller goes on only
    /// when the callee returns `Ok`, so only what its `Ok` branches (with the header calls
    /// they make) commit counts, not e.g. a `tx` in its `on Timeout`.
    fn callee_commits(&self, callee: &str) -> bool {
        let Some(cidx) = self.spec.actions.iter().position(|a| a.name == callee) else { return false };
        self.commits_before_ok_return()[cidx]
    }

    /// Whether running `stmts` (inside a `tx` if `in_tx`) passes a commit point.
    fn stmts_commit(&self, stmts: &[Stmt], in_tx: bool) -> bool {
        stmts_pass_commit(stmts, in_tx, &|callee| self.callee_commits(callee))
    }

    /// Per action, whether a run of it that returns `Ok` passes a commit point: its `Ok`
    /// branches (every branch if it has none) commit by `stmts_pass_commit`. A least fixpoint
    /// over the call graph, so recursive calls settle.
    fn commits_before_ok_return(&self) -> &[bool] {
        self.commits_before_ok.get_or_init(|| {
            let actions = &self.spec.actions;
            let index_of: std::collections::HashMap<&str, usize> =
                actions.iter().enumerate().rev().map(|(i, a)| (a.name.as_str(), i)).collect();
            let mut commits = vec![false; actions.len()];
            loop {
                let mut changed = false;
                for aidx in 0..actions.len() {
                    if commits[aidx] {
                        continue;
                    }
                    let has_ok = actions[aidx].branches.iter().any(|b| b.category == ErrorCategory::Ok);
                    let branches = actions[aidx].branches.iter().zip(self.summary.branch_stmts(aidx));
                    let callee_commits = |callee: &str| index_of.get(callee).is_some_and(|&c| commits[c]);
                    if branches
                        .filter(|(branch, _)| !has_ok || branch.category == ErrorCategory::Ok)
                        .any(|(_, stmts)| stmts_pass_commit(stmts, false, &callee_commits))
                    {
                        commits[aidx] = true;
                        changed = true;
                    }
                }
                if !changed {
                    return commits;
                }
            }
        })
    }

    /// `classify_block` for an `if`; returns whether some arm falls through. Each arm starts
    /// from the path before the `if` (the then-arm's writes are set aside while the else-arm
    /// runs); afterwards the path keeps the writes of the arms that fall through, and when
    /// only one arm does, its branch condition holds after the `if` too. An arm that returns
    /// ends its paths: its writes (and the header calls placed before its `return`) do not
    /// reach the statements after the `if`. Done in place: copying the path per arm made
    /// `written` grow threefold per `if`.
    #[allow(clippy::too_many_arguments)]
    fn classify_if(
        &mut self,
        cond: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        rows: &[(String, usize)],
        params: &[ParamDecl],
        env: &mut Env,
        path: &mut WritePath,
        run: &mut ClassifyRun,
        out: &mut Vec<RowWrite>,
    ) -> bool {
        let (conditions_before, written_before, epoch_before) = (path.conditions.len(), path.written.len(), path.epoch);
        path.assume(cond);
        let then_falls_through = self.classify_block(then_body, rows, params, env, path, run, out);
        path.truncate_conditions(conditions_before);
        let then_written = path.written.split_off(written_before);
        let then_committed = then_falls_through && path.epoch != epoch_before;
        path.epoch = epoch_before;
        path.push_condition(cond, false);
        let else_falls_through = self.classify_block(else_body, rows, params, env, path, run, out);
        path.truncate_conditions(conditions_before);
        let else_committed = else_falls_through && path.epoch != epoch_before;
        path.epoch = epoch_before;
        if !else_falls_through {
            path.written.truncate(written_before);
        }
        if then_falls_through {
            for w in then_written {
                if !path.written[written_before..].contains(&w) {
                    path.written.push(w);
                }
            }
        }
        // The branch condition was read before the `if`; a commit point in an arm that falls
        // through makes it stale like every earlier condition.
        match (then_falls_through, else_falls_through) {
            (true, false) => path.assume(cond),
            (false, true) => path.push_condition(cond, false),
            _ => {}
        }
        if then_committed || else_committed {
            path.start_new_epoch();
        }
        then_falls_through || else_falls_through
    }

    /// The `(row, field)` cells a statement itself writes (not those of nested blocks), as
    /// `path.written` records them: an assignment's cell, `state` of a deleted row (of every
    /// row of the type for `delete R by(key)`, written `(R, state)`), the cells an upsert sets
    /// on any row of its type (`(R, field)`, see `WrittenCells::alias`), and what a call may
    /// write (`cells_written_by_call`).
    fn cells_written_by(&self, st: &Stmt, rows: &[(String, usize)]) -> Vec<(String, String)> {
        match &st.kind {
            StmtKind::Assign { target_name, field_name, .. } => vec![(target_name.clone(), field_name.clone())],
            StmtKind::Delete { target_name, .. } => vec![(target_name.clone(), "state".to_string())],
            StmtKind::Upsert { res_name, fields, .. } => {
                let mut cells = vec![(res_name.clone(), "state".to_string())];
                cells.extend(fields.iter().map(|(field, _)| (res_name.clone(), field.clone())));
                cells
            }
            StmtKind::Call { .. } | StmtKind::LetCall { .. } => self.cells_written_by_call(st, rows),
            _ => Vec::new(),
        }
    }

    /// The `(row, field)` cells of the caller's rows a `call` statement may write (directly or
    /// through its callees; `state` for state changes and deletes): the cells of the row
    /// passed for a parameter the callee writes, and for rows the callee does not get from
    /// this caller by name (rows it selects or that a `ref` points at), the cells of any row of
    /// that type (`(R, field)`, see `WrittenCells::alias`).
    fn cells_written_by_call(&self, call: &Stmt, rows: &[(String, usize)]) -> Vec<(String, String)> {
        let (StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. }) = &call.kind else { return Vec::new() };
        let Some(cidx) = self.spec.actions.iter().position(|a| a.name == *callee) else { return Vec::new() };
        let callee_params = &self.spec.actions[cidx].params;
        let mut cells = Vec::new();
        for &(row, cell) in &self.summary.actions[cidx].writes {
            let Some(ridx) = summary::row_type(self.spec, callee_params, row) else { continue };
            let field = match cell {
                symexec::Cell::Field(f) => self.spec.resources[ridx].fields[f].name.clone(),
                symexec::Cell::State | symexec::Cell::Alive => "state".to_string(),
            };
            let passed_row = match row {
                summary::RowRef::Param(i) => match args.get(i).map(|a| &a.kind) {
                    Some(ExprKind::Ident { name, .. }) if Self::row_var_res(rows, name).is_some() => Some(name.clone()),
                    _ => None,
                },
                _ => None,
            };
            // A row the callee does not get by name may be any row of its type.
            let row_name = passed_row.unwrap_or_else(|| self.spec.resources[ridx].name.clone());
            push_unique(&mut cells, (row_name, field));
        }
        cells
    }

    #[allow(clippy::too_many_arguments)]
    fn classify_assignment(
        &mut self,
        rows: &[(String, usize)],
        params: &[ParamDecl],
        env: &mut Env,
        path: &WritePath,
        run: &mut ClassifyRun,
        ordinal: usize,
        target: &str,
        field: &str,
        value: &Expr,
    ) -> ArgWrite {
        // Before the first `tx` the rows still hold what the permission read.
        let fresh_permission = if path.epoch == 0 { run.fresh_permission.clone() } else { None };
        let Some(fresh_permission) = fresh_permission else {
            return self.classify_assignment_under(rows, params, env, path, run, ordinal, target, field, value);
        };
        self.solver.push();
        self.solver.assert(fresh_permission);
        let write = self.classify_assignment_under(rows, params, env, path, run, ordinal, target, field, value);
        self.solver.pop();
        write
    }

    /// `classify_assignment` under the assertions in force.
    #[allow(clippy::too_many_arguments)]
    fn classify_assignment_under(
        &mut self,
        rows: &[(String, usize)],
        params: &[ParamDecl],
        env: &mut Env,
        path: &WritePath,
        run: &mut ClassifyRun,
        ordinal: usize,
        target: &str,
        field: &str,
        value: &Expr,
    ) -> ArgWrite {
        let Some(ridx) = Self::row_var_res(rows, target) else { return ArgWrite::Debit };
        let Some(fidx) = self.spec.resources[ridx].fields.iter().position(|f| f.name == field) else {
            return ArgWrite::Debit; // `.state`
        };
        if self.spec.resources[ridx].fields[fidx].ty != ValueType::Int || !Self::expr_reads_field(value, target, field) {
            return ArgWrite::Debit;
        }
        // Rows a concrete run pinned to slots are known apart; the relaxed run's slots are
        // placeholders (rebound below), so there any two rows of a type may be one.
        let aliasing = WrittenCells { rows, env, concrete_rows: !run.abstract_row_atoms };
        let value_reads_written = aliasing.reads_written(self.spec, &path.written, value, Some((target, field)));
        if value_reads_written && run.abstract_row_atoms {
            return ArgWrite::Debit;
        }
        let old_value = Expr {
            loc: value.loc,
            kind: ExprKind::Field {
                target: Box::new(Expr {
                    loc: value.loc,
                    kind: ExprKind::Ident { name: target.to_string(), state_res_idx: None, state_val_idx: None, system_idx: None },
                    ty: ValueType::Resource { name: self.spec.resources[ridx].name.clone(), res_idx: Some(ridx) },
                    origin_layer: value.origin_layer,
                }),
                field: field.to_string(),
                res_idx: Some(ridx),
                field_idx: Some(fidx),
            },
            ty: ValueType::Int,
            origin_layer: value.origin_layer,
        };
        let kept_conditions: Vec<usize> = (0..path.conditions.len())
            .filter(|&i| !path.condition_is_stale(i) && !aliasing.reads_written(self.spec, &path.written, &path.conditions[i].0, None))
            .collect();
        let conditions: Vec<&(Expr, bool)> = kept_conditions.iter().map(|&i| &path.conditions[i]).collect();
        if value_reads_written {
            // The value is not the pre-state's, so nothing bounds it: a debit, unless this
            // run's aliasing cannot reach the write at all (e.g. `assume a != c` with a == c).
            return match self.conditions_satisfiable(env, &conditions) {
                SatResult::Unsat => ArgWrite::Credit,
                SatResult::Sat(_) | SatResult::Unknown => ArgWrite::Debit,
            };
        }
        let reads_param = |k: usize| {
            let name = &params[k]._name;
            name == target || Self::expr_mentions_ident(value, name) || conditions.iter().any(|(cond, _)| Self::expr_mentions_ident(cond, name))
        };
        if run.abstract_row_atoms {
            // The relaxed permission reads no rows: only the aliasings of the arguments this
            // write reads can differ, so try just those.
            let read: Vec<bool> = (0..params.len()).map(reads_param).collect();
            let Some(aliasings) = self.param_row_assignments(params, &read) else { return ArgWrite::Debit };
            for rows in aliasings {
                let saved = env.vars.len();
                for k in (0..params.len()).filter(|&k| read[k] && matches!(params[k].ty, ValueType::Resource { .. })) {
                    env.push(&params[k]._name, Val::Int(LinExpr::constant(rows[k] as i64)));
                }
                let result = self.write_can_decrease(env, &conditions, value, &old_value);
                env.vars.truncate(saved);
                if !matches!(result, SatResult::Unsat) {
                    return ArgWrite::Debit;
                }
            }
            return ArgWrite::Credit;
        }
        // The query reads only the rows of the parameters it mentions (and, under the
        // permission, those the permission mentions) and assumes the conditions kept above
        // (which ones depends on the aliasing too): aliasings that agree on both agree.
        let query_key: Option<QueryKey> = run.param_rows.as_ref().map(|param_rows| {
            let rows = (0..params.len()).filter(|&k| run.permission_params[k] || reads_param(k)).map(|k| param_rows[k]).collect();
            (ordinal, rows, kept_conditions.clone())
        });
        if let Some(write) = query_key.as_ref().and_then(|key| run.memo.by_query.get(key)) {
            return *write;
        }
        let can_decrease = self.write_can_decrease(env, &conditions, value, &old_value);
        let write = match can_decrease {
            SatResult::Unsat => ArgWrite::Credit,
            SatResult::Sat(_) | SatResult::Unknown => ArgWrite::Debit,
        };
        if let Some(key) = query_key {
            run.memo.by_query.insert(key, write);
        }
        write
    }

    /// Can the `(condition, holds)` pairs hold together (under the assertions in force)?
    fn conditions_satisfiable(&mut self, env: &mut Env, conditions: &[&(Expr, bool)]) -> SatResult {
        self.solver.push();
        for (cond, holds) in conditions {
            let c = self.eval_expr(env, cond).into_bool();
            self.solver.assert(if *holds { c } else { BoolExpr::not(c) });
        }
        let result = self.solver.check_sat();
        self.solver.pop();
        result
    }

    /// Can `value` be below `old_value` (the cell's value before the write) when the
    /// `(condition, holds)` pairs hold?
    fn write_can_decrease(&mut self, env: &mut Env, conditions: &[&(Expr, bool)], value: &Expr, old_value: &Expr) -> SatResult {
        self.solver.push();
        for (cond, holds) in conditions {
            let c = self.eval_expr(env, cond).into_bool();
            self.solver.assert(if *holds { c } else { BoolExpr::not(c) });
        }
        let new = self.eval_expr(env, value).into_int();
        let old = self.eval_expr(env, old_value).into_int();
        self.solver.assert(BoolExpr::lt(&new, &old));
        let result = self.solver.check_sat();
        self.solver.pop();
        result
    }

    fn fresh_actor(&mut self) -> LinExpr {
        let v = self.solver.fresh_int();
        Self::assert_domain(&mut self.solver, v, self.actor_count);
        LinExpr::var(v)
    }

    fn fresh_row(&mut self) -> Val {
        let v = self.solver.fresh_int();
        Self::assert_domain(&mut self.solver, v, self.opts.scope);
        Val::Int(LinExpr::var(v))
    }

    /// An unconstrained value of the type (rows and actors within their slot domains).
    fn fresh_value_of(&mut self, ty: &ValueType) -> Val {
        match ty {
            ValueType::Bool => Val::Bool(BoolExpr::Var(self.solver.fresh_bool())),
            ValueType::Resource { .. } => self.fresh_row(),
            ValueType::Actor => Val::Int(self.fresh_actor()),
            _ => Val::Int(LinExpr::var(self.solver.fresh_int())),
        }
    }

    /// `unrelated_actor_permitted` over every aliasing of the arguments that matter.
    #[allow(clippy::too_many_arguments)]
    fn unrelated_actor_permitted_any_aliasing(
        &mut self,
        action_idx: usize,
        params: &[ParamDecl],
        perms_for_act: &[usize],
        ridx: usize,
        unowned: &[ArgRow],
        staff_gidx: Option<usize>,
        internal_gidx: Option<usize>,
    ) -> SatResult {
        // Same-type arguments may be distinct rows or aliases; concrete rows keep queries small.
        let mut relevant = self.params_mentioned_by_permissions(action_idx, params.len());
        for &(ArgRow::Param(k) | ArgRow::ParamRef(k, _)) in unowned {
            relevant[k] = true;
        }
        // One relaxed query usually settles it (the permission needs authority over a row
        // the actor lacks it over); only otherwise is every aliasing tried.
        if self.unrelated_actor_refuted_unaliased(params, perms_for_act, ridx, unowned, staff_gidx, internal_gidx) {
            return SatResult::Unsat;
        }
        let mut outcome = SatResult::Unsat;
        for rows in self.param_row_choices(params, &relevant) {
            if self.out_of_time() {
                return SatResult::Unknown;
            }
            match self.unrelated_actor_permitted(params, perms_for_act, ridx, unowned, rows.as_deref(), staff_gidx, internal_gidx) {
                SatResult::Sat(m) => return SatResult::Sat(m),
                SatResult::Unknown => outcome = SatResult::Unknown,
                SatResult::Unsat => {}
            }
        }
        outcome
    }

    /// `unrelated_actor_permitted` is unsatisfiable for every aliasing, shown with one query
    /// under the unaliased relaxation (see `RowRelaxation`).
    #[allow(clippy::too_many_arguments)]
    fn unrelated_actor_refuted_unaliased(
        &mut self,
        params: &[ParamDecl],
        perms_for_act: &[usize],
        ridx: usize,
        unowned: &[ArgRow],
        staff_gidx: Option<usize>,
        internal_gidx: Option<usize>,
    ) -> bool {
        self.solver.push();
        for group in [staff_gidx, internal_gidx].into_iter().flatten() {
            self.solver.assert(BoolExpr::not(BoolExpr::Var(self.actor_in_group[group][0])));
        }
        let mut arg_vals = Vec::with_capacity(params.len());
        for p in params {
            // Row arguments are never evaluated directly under the relaxation.
            let val = self.fresh_value_of(&p.ty);
            arg_vals.push(val);
        }
        let mut any_permission = Vec::new();
        let mut authority_relaxations = Vec::new();
        for &pi in perms_for_act {
            let perm = &self.spec.permissions[pi];
            let mut rx = RowRelaxation::new(&perm.param_names[1..], params);
            let mut env = Env::new();
            env.push(&perm.param_names[0], Val::Int(LinExpr::constant(0)));
            for (k, val) in arg_vals.iter().enumerate() {
                env.push(&perm.param_names[k + 1], val.clone());
            }
            any_permission.push(self.eval_relaxed(&mut env, &perm.body, &mut rx));
            authority_relaxations.push(rx);
        }
        // Every permission's relaxation names the same argument cells and relations by
        // parameter index, so the actor's lack of authority is stated once per relaxation.
        for rx in &mut authority_relaxations {
            for &row in unowned {
                let authority = self.relaxed_authority(ridx, row, rx);
                self.solver.assert(BoolExpr::not(authority));
            }
        }
        self.solver.assert(BoolExpr::or(any_permission));
        let refuted = matches!(self.solver.check_sat(), SatResult::Unsat);
        self.solver.pop();
        refuted
    }

    /// Can a non-staff, non-internal actor (slot 0) without authority over any of the `unowned`
    /// argument rows (resource `ridx`; parameter `k` at row `rows[k]`) pass any of the
    /// action's permissions?
    #[allow(clippy::too_many_arguments)]
    fn unrelated_actor_permitted(
        &mut self,
        params: &[ParamDecl],
        perms_for_act: &[usize],
        ridx: usize,
        unowned: &[ArgRow],
        rows: Option<&[usize]>,
        staff_gidx: Option<usize>,
        internal_gidx: Option<usize>,
    ) -> SatResult {
        self.solver.push();
        let row_vals: Vec<LinExpr> = (0..params.len())
            .map(|k| match params[k].ty {
                ValueType::Resource { res_idx: Some(_), .. } => self.param_row_value(rows, k),
                _ => LinExpr::constant(0),
            })
            .collect();
        if let Some(sg) = staff_gidx {
            self.solver.assert(BoolExpr::not(BoolExpr::Var(self.actor_in_group[sg][0])));
        }
        if let Some(ig) = internal_gidx {
            self.solver.assert(BoolExpr::not(BoolExpr::Var(self.actor_in_group[ig][0])));
        }
        for &row in unowned {
            let authority = match row {
                ArgRow::Param(k) => self.at_row(&row_vals[k], |slot| self.actor_has_authority_over(0, ridx, slot)),
                ArgRow::ParamRef(k, field) => match self.arg_row_type(params, ArgRow::Param(k)) {
                    // The referenced row is whichever row the field of the holder row holds.
                    Some(holder) => self.at_row(&row_vals[k], |holder_slot| match &self.pre[holder].fields[field][holder_slot] {
                        Val::Int(referenced) => self.at_row(referenced, |slot| self.actor_has_authority_over(0, ridx, slot)),
                        Val::Bool(_) => BoolExpr::False,
                    }),
                    None => BoolExpr::False,
                },
            };
            self.solver.assert(BoolExpr::not(authority));
        }
        let mut arg_vals = Vec::with_capacity(params.len());
        for (k, ap) in params.iter().enumerate() {
            let val = match ap.ty {
                ValueType::Bool => Val::Bool(BoolExpr::Var(self.solver.fresh_bool())),
                ValueType::Resource { res_idx: Some(_), .. } => Val::Int(row_vals[k].clone()),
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
    /// Only `x.f = v` with `v >= x.f` provable (see `classify_row_writes`).
    Credit,
    /// Any other assignment, a state change, or a delete.
    Debit,
}

/// The flow a write classification runs over: an action's branches or an event's handlers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum FlowOwner {
    Action(usize),
    Event(usize),
}

/// A row an action is handed: a resource parameter, or the row a `ref` field of one points at.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ArgRow {
    Param(usize),
    /// Parameter `.0`'s `ref` field `.1` (`c.acct`).
    ParamRef(usize, usize),
}

/// What a call or spawn argument passes, for the confused-deputy summaries.
#[derive(Clone)]
enum DeputyArg {
    /// A row the caller was handed.
    Row(ArgRow),
    /// A row of this type the caller selected by value (named as in the caller's source).
    Selected(usize, String),
    /// Anything else (scalars, created rows).
    Other,
}

/// A `call` or `spawn` with an argument list.
struct DeputyCallSite {
    target: FlowOwner,
    args: Vec<DeputyArg>,
    loc: SrcLoc,
}

/// How a flow (with everything it calls and spawns) writes the rows it is handed, and which
/// types it debits rows of that it selects by value.
#[derive(Clone, Default)]
struct DeputyFlow {
    /// Every write to the flow's argument rows: its own (classified without permissions,
    /// since a callee acts for whoever calls it) and its callees' and spawned events'.
    args: Vec<(ArgRow, ArgWrite)>,
    /// Only the callees' and spawned events' writes to the flow's argument rows.
    via_calls: Vec<(ArgRow, ArgWrite)>,
    selected_debits: Vec<usize>,
}

/// `DeputyFlow` of every action, then every event.
struct DeputyFlows {
    action_count: usize,
    flows: Vec<DeputyFlow>,
}

impl DeputyFlows {
    fn of(&self, owner: FlowOwner) -> &DeputyFlow {
        match owner {
            FlowOwner::Action(a) => &self.flows[a],
            FlowOwner::Event(e) => &self.flows[self.action_count + e],
        }
    }

    /// Rows selected by value that a call or spawn debits, as `(type, description)`: rows the
    /// target selects itself, and selected rows the caller passes to it that it debits.
    fn selected_debits_at(&self, verifier: &Verifier, site: &DeputyCallSite) -> Vec<(usize, String)> {
        let target = self.of(site.target);
        let target_name = match site.target {
            FlowOwner::Action(a) => &verifier.spec.actions[a].name,
            FlowOwner::Event(e) => &verifier.spec.events[e].name,
        };
        let mut debits: Vec<(usize, String)> = target.selected_debits.iter().map(|&t| (t, format!("selected inside {}", target_name))).collect();
        for &(row, w) in &target.args {
            if w != ArgWrite::Debit {
                continue;
            }
            let (ArgRow::Param(p) | ArgRow::ParamRef(p, _)) = row;
            let Some(DeputyArg::Selected(t, name)) = site.args.get(p) else { continue };
            match row {
                ArgRow::Param(_) => debits.push((*t, name.clone())),
                ArgRow::ParamRef(_, f) => {
                    if let Some(referenced) = summary_ref_target(verifier.spec, *t, f) {
                        debits.push((referenced, format!("{}.{}", name, verifier.spec.resources[*t].fields[f].name)));
                    }
                }
            }
        }
        debits
    }
}

/// Joins `w` into the write recorded for `row`; returns whether that changed it.
fn join_arg_write(writes: &mut Vec<(ArgRow, ArgWrite)>, row: ArgRow, w: ArgWrite) -> bool {
    match writes.iter_mut().find(|(r, _)| *r == row) {
        Some((_, existing)) if *existing >= w => false,
        Some((_, existing)) => {
            *existing = w;
            true
        }
        None => {
            writes.push((row, w));
            true
        }
    }
}

/// The type a `ref` field of a resource points at.
fn summary_ref_target(spec: &Spec, ridx: usize, field: usize) -> Option<usize> {
    match spec.resources.get(ridx)?.fields.get(field)?.ty {
        ValueType::Resource { res_idx: Some(t), .. } => Some(t),
        _ => None,
    }
}

/// The unaliased relaxation of a query over an action's arguments: each row argument is a
/// row of its own whose cells and relations are fresh unknowns, shared by every mention of
/// the same argument (`p.f`, `rel(actor, p)`), but unrelated to the other arguments, the
/// rules and the state. Every concrete aliasing maps onto it (give each unknown the value
/// the concrete cell or relation has), so a query unsatisfiable under the relaxation is
/// unsatisfiable under every aliasing: one small query instead of one per aliasing. It
/// proves nothing when satisfiable.
struct RowRelaxation {
    /// Name of each row argument in the evaluated expression, with its parameter index.
    row_args: Vec<(String, usize)>,
    ints: std::collections::HashMap<(usize, usize), usize>,
    relations: std::collections::HashMap<(usize, String, String), usize>,
}

impl RowRelaxation {
    /// For an expression naming the action's parameters `names` (a permission's, after its
    /// actor parameter).
    fn new(names: &[String], params: &[ParamDecl]) -> Self {
        let row_args = names
            .iter()
            .zip(params)
            .enumerate()
            .filter(|(_, (_, p))| matches!(p.ty, ValueType::Resource { .. }))
            .map(|(k, (name, _))| (name.clone(), k))
            .collect();
        RowRelaxation { row_args, ints: Default::default(), relations: Default::default() }
    }

    fn mentions_row_arg(&self, e: &Expr) -> bool {
        self.row_args.iter().any(|(name, _)| Verifier::expr_mentions_ident(e, name))
    }

    /// The parameter index of a row argument named by `e`.
    fn row_arg(&self, e: &Expr) -> Option<usize> {
        match &e.kind {
            ExprKind::Ident { name, .. } => self.row_args.iter().find(|(n, _)| n == name).map(|&(_, k)| k),
            _ => None,
        }
    }

    /// Argument `k`'s cell for field `f`.
    fn field(&mut self, solver: &mut Solver, k: usize, f: usize) -> LinExpr {
        LinExpr::var(*self.ints.entry((k, f)).or_insert_with(|| solver.fresh_int()))
    }

    /// Whether relation `rel` holds between the things keyed `a` and `b` (see
    /// `Verifier::relaxed_key`).
    fn relation(&mut self, solver: &mut Solver, rel: usize, a: &str, b: &str) -> BoolExpr {
        BoolExpr::Var(*self.relations.entry((rel, a.to_string(), b.to_string())).or_insert_with(|| solver.fresh_bool()))
    }
}

/// One classification run of `Verifier::classify_row_writes`: the aliasing it runs under and
/// what earlier runs settled.
struct ClassifyRun {
    /// Row of each resource parameter (`None`: symbolic rows).
    param_rows: Option<Vec<usize>>,
    /// Assume the permissions with every atom that reads a row argument replaced by an
    /// unknown truth value: weaker, so only credits are conclusive (see `classify_row_writes`).
    abstract_row_atoms: bool,
    /// Whether a debit this run finds is final (see `WriteMemo::settled`): not in the runs
    /// that only try to settle credits early (relaxed permission, or symbolic rows ahead of
    /// the concrete aliasings).
    debits_conclusive: bool,
    /// Parameters the assumed permissions mention.
    permission_params: Vec<bool>,
    /// The assumed permissions in full, when some conjunct reads row fields; it holds only
    /// before the flow's first `tx` (only the conjuncts that read no rows are asserted for
    /// the whole run).
    fresh_permission: Option<BoolExpr>,
    memo: WriteMemo,
}

/// Results shared by the runs of one classification, per write (numbered in body order,
/// which every run visits identically).
#[derive(Default)]
struct WriteMemo {
    /// A result no further aliasing can change: a debit (some aliasing shows one; results
    /// join by `max`), or a credit proved without the permission.
    settled: Vec<Option<ArgWrite>>,
    /// Query results by `QueryKey`.
    by_query: std::collections::HashMap<QueryKey, ArgWrite>,
}

/// What decides a write's classification query in one run: the write's ordinal, the rows of
/// the parameters the query reads, and the indices of the path conditions it assumes.
type QueryKey = (usize, Vec<usize>, Vec<usize>);

/// The cells a classification path already wrote, seen from one run's aliasing: a read of
/// `x.f` is not the pre-state's value when some written `y.f` may be the same cell, i.e. `x`
/// and `y` are the same variable or two rows of one type this run does not keep apart. (By
/// name alone, `c.bonus = 0 - 5` would leave a read of `a.bonus` looking untouched although
/// `a` may be `c`.)
struct WrittenCells<'r> {
    /// The flow's row variables and their types.
    rows: &'r [(String, usize)],
    env: &'r Env,
    /// Whether parameter rows bound to constant slots are the rows they denote (two
    /// different slots: two different rows).
    concrete_rows: bool,
}

/// The `(row, field)` cells `expr` reads as `row.field`. `row` is the row variable read
/// through, or the name of the row's resource when the row is reached another way (through a
/// `ref` field, `c.acct.bonus`, or a quantifier, `exists y: Account => y.bonus == 1`: some
/// `Account` row): such a read may alias any written row of that type (see
/// `WrittenCells::alias`).
/// The top-level `and`-conjuncts of `expr`.
/// Whether running `stmts` (inside a `tx` if `in_tx`) passes a commit point: a top-level
/// `tx`, a write, delete, create or upsert outside a `tx` (committed on its own), or a call
/// outside a `tx` to an action that commits (`callee_commits`). Inside a `tx` everything
/// joins it.
fn stmts_pass_commit(stmts: &[Stmt], in_tx: bool, callee_commits: &dyn Fn(&str) -> bool) -> bool {
    if in_tx {
        return false;
    }
    stmts.iter().any(|st| match &st.kind {
        StmtKind::Tx { .. } | StmtKind::Assign { .. } | StmtKind::Delete { .. } | StmtKind::Create { .. } | StmtKind::Upsert { .. } => true,
        StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => callee_commits(callee),
        StmtKind::If { then_body, else_body, .. } => {
            stmts_pass_commit(then_body, in_tx, callee_commits) || stmts_pass_commit(else_body, in_tx, callee_commits)
        }
        StmtKind::ForQuery { body, .. } => stmts_pass_commit(body, in_tx, callee_commits),
        _ => false,
    })
}

fn conjuncts_of<'e>(expr: &'e Expr, out: &mut Vec<&'e Expr>) {
    match &expr.kind {
        ExprKind::Binary { op: BinaryOp::And, lhs, rhs } => {
            conjuncts_of(lhs, out);
            conjuncts_of(rhs, out);
        }
        _ => out.push(expr),
    }
}

fn collect_field_reads<'e>(expr: &'e Expr, out: &mut Vec<(&'e str, &'e str)>) {
    collect_field_reads_scoped(expr, &mut Vec::new(), out);
}

/// `collect_field_reads` with the quantifier variables in scope, `(variable, resource)`
/// innermost last. A quantifier variable ranges over every row of its resource, so a read
/// through it is recorded under the resource's name; a flow variable it shadows is not meant.
fn collect_field_reads_scoped<'e>(expr: &'e Expr, quantified: &mut Vec<(&'e str, &'e str)>, out: &mut Vec<(&'e str, &'e str)>) {
    match &expr.kind {
        ExprKind::Field { target, field, .. } => {
            match (&target.kind, &target.ty) {
                (ExprKind::Ident { name, .. }, _) => {
                    let bound_resource = quantified.iter().rev().find(|(var, _)| var == name).map(|&(_, res)| res);
                    out.push((bound_resource.unwrap_or(name), field));
                }
                (_, ValueType::Resource { name, .. }) => out.push((name, field)),
                _ => {}
            }
            collect_field_reads_scoped(target, quantified, out);
        }
        ExprKind::Unary { operand, .. } => collect_field_reads_scoped(operand, quantified, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_field_reads_scoped(lhs, quantified, out);
            collect_field_reads_scoped(rhs, quantified, out);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_field_reads_scoped(arg0, quantified, out);
            collect_field_reads_scoped(arg1, quantified, out);
        }
        ExprKind::InGroup { actor, .. } => collect_field_reads_scoped(actor, quantified, out),
        ExprKind::Quant { var_name, res_name, body, .. } => {
            quantified.push((var_name, res_name));
            collect_field_reads_scoped(body, quantified, out);
            quantified.pop();
        }
        _ => {}
    }
}

/// How two row names relate under one run's aliasing.
#[derive(Clone, Copy, PartialEq)]
enum RowAlias {
    Same,
    Maybe,
    Distinct,
}

impl WrittenCells<'_> {
    /// Whether `expr` reads a cell in `written`. `assigned` is the cell being assigned: reading
    /// it (under any name that is surely the same row) is consistent with the old value the
    /// write is compared with, so it does not count.
    fn reads_written(&self, spec: &Spec, written: &[(String, String)], expr: &Expr, assigned: Option<(&str, &str)>) -> bool {
        if written.is_empty() {
            return false;
        }
        let mut reads = Vec::new();
        collect_field_reads(expr, &mut reads);
        reads.iter().any(|&(read_row, read_field)| {
            let is_assigned_cell =
                assigned.is_some_and(|(target, field)| field == read_field && self.alias(spec, read_row, target) == RowAlias::Same);
            !is_assigned_cell
                && written.iter().any(|(written_row, written_field)| {
                    written_field == read_field && self.alias(spec, read_row, written_row) != RowAlias::Distinct
                })
        })
    }

    /// `x` and `y` are row variables, or a resource name standing for any row of it (written
    /// by `delete R by(key)`, an upsert or a callee that selects its rows; read through a `ref`
    /// field).
    fn alias(&self, spec: &Spec, x: &str, y: &str) -> RowAlias {
        if x == y {
            return RowAlias::Same;
        }
        let type_of = |name: &str| Verifier::row_var_res(self.rows, name).or_else(|| spec.resources.iter().position(|r| r.name == name));
        match (type_of(x), type_of(y)) {
            (Some(tx), Some(ty)) if tx != ty => return RowAlias::Distinct,
            (Some(_), Some(_)) => {}
            // A name whose row type is unknown may be any row: keeping it apart could evaluate
            // a read of a written cell on the pre-state.
            _ => return RowAlias::Maybe,
        }
        match (self.concrete_slot(x), self.concrete_slot(y)) {
            (Some(sx), Some(sy)) if sx == sy => RowAlias::Same,
            (Some(_), Some(_)) => RowAlias::Distinct,
            _ => RowAlias::Maybe,
        }
    }

    /// The slot a row variable is pinned to in a concrete run.
    fn concrete_slot(&self, name: &str) -> Option<i64> {
        if !self.concrete_rows {
            return None;
        }
        match self.env.vars.iter().rev().find(|(n, _)| n == name) {
            Some((_, Val::Int(slot))) if slot.terms.is_empty() => Some(slot.constant),
            _ => None,
        }
    }
}

impl WriteMemo {
    fn settled_at(&self, ordinal: usize) -> Option<ArgWrite> {
        self.settled.get(ordinal).copied().flatten()
    }

    fn record(&mut self, ordinal: usize, write: ArgWrite) {
        if self.settled.len() <= ordinal {
            self.settled.resize(ordinal + 1, None);
        }
        if write == ArgWrite::Debit {
            self.settled[ordinal] = Some(ArgWrite::Debit);
        }
    }

    /// Settles the credits of a run whose debits are inconclusive.
    fn settle_credits(&mut self, writes: &[RowWrite]) {
        if self.settled.len() < writes.len() {
            self.settled.resize(writes.len(), None);
        }
        for (ordinal, w) in writes.iter().enumerate() {
            if w.write == ArgWrite::Credit {
                self.settled[ordinal] = Some(ArgWrite::Credit);
            }
        }
    }

    fn all_settled(&self) -> bool {
        self.settled.iter().all(Option::is_some)
    }
}

/// A write to a row variable (or `Res by(key)` for a keyed delete), classified for the
/// confused-deputy check.
#[derive(Clone)]
struct RowWrite {
    row: String,
    write: ArgWrite,
    loc: SrcLoc,
}

/// Path facts while classifying writes: dominating conditions (`(cond, holds)`), the
/// `(row, field)` pairs already written on the path, and which transaction the path is in.
#[derive(Clone, Default)]
struct WritePath {
    conditions: Vec<(Expr, bool)>,
    /// Per condition, the `epoch` it was read in.
    read_in: Vec<usize>,
    written: Vec<(String, String)>,
    /// Number of enclosing `tx` blocks.
    tx_depth: usize,
    /// Which stretch of the flow between commit points the path is in: entering or leaving a
    /// top-level `tx` starts a new one, since other flows run in between and every row read
    /// before holds some other valid values now (see README, "Between transactions").
    epoch: usize,
    /// Epochs handed out so far on this path (also by `if` arms whose epoch was undone), so
    /// a new epoch never equals an older one.
    epochs_used: usize,
}

impl WritePath {
    /// Adds a condition that holds on the path, one conjunct at a time: a conjunct reading a
    /// written cell is dropped later (see `WrittenCells`) without taking the others with it.
    fn assume(&mut self, cond: &Expr) {
        match &cond.kind {
            ExprKind::Binary { op: BinaryOp::And, lhs, rhs } => {
                self.assume(lhs);
                self.assume(rhs);
            }
            _ => self.push_condition(cond, true),
        }
    }

    fn push_condition(&mut self, cond: &Expr, holds: bool) {
        self.conditions.push((cond.clone(), holds));
        self.read_in.push(self.epoch);
    }

    fn truncate_conditions(&mut self, len: usize) {
        self.conditions.truncate(len);
        self.read_in.truncate(len);
    }

    /// Moves the path past a commit point.
    fn start_new_epoch(&mut self) {
        self.epochs_used += 1;
        self.epoch = self.epochs_used;
    }

    /// After a write, delete, create or upsert: outside a `tx` it commits on its own, so
    /// later statements run in a new epoch (as after a callee that writes outside a `tx`).
    fn commit_if_outside_tx(&mut self) {
        if self.tx_depth == 0 {
            self.start_new_epoch();
        }
    }

    /// Whether condition `i` was read before the last commit point and reads rows: those rows
    /// may hold other values now, so the condition proves nothing about them ("check
    /// conditions inside the `tx` that writes"). Conditions on parameters stay true.
    fn condition_is_stale(&self, i: usize) -> bool {
        if self.read_in[i] == self.epoch {
            return false;
        }
        let mut reads = Vec::new();
        collect_field_reads(&self.conditions[i].0, &mut reads);
        !reads.is_empty()
    }
}

/// Lock acquisition order across all flows.
struct LockGraph {
    /// `adj[a]` contains `b` when some flow locks a `b` row while holding an `a` row.
    adj: Vec<Vec<usize>>,
    edge_flows: Vec<(usize, usize, String, SrcLoc)>,
    /// `(resource, flow, loc)`: a second row of the same type locked inside an enclosing tx.
    same_type_nested: Vec<(usize, String, SrcLoc)>,
}

/// Outcome of `Verifier::dispatch_idempotency`.
enum DispatchIdempotency {
    /// Redelivery finds the row in a state whose handler does nothing.
    NoOpOnRedelivery,
    /// The transition commits after other effects (the handler's transactions, in order).
    SplitTx(summary::TxSequence),
    /// Dispatch does not show idempotency; the flow is checked by double execution.
    NotShown,
}

/// Flows named in a write-race message.
const MAX_LISTED_FLOWS: usize = 5;

/// The writes of one flow to one cell (resource field), for the write-race check.
struct CellWriter {
    /// Index of the flow's first write of the cell in the list of all writes.
    first_write: usize,
    /// Index of the flow's first write of the cell outside a lock of the row, if any.
    first_unlocked_write: Option<usize>,
}

impl CellWriter {
    /// The write that stands for the flow in a race: its first unlocked write (what makes
    /// the race possible), else its first write.
    fn representative(&self) -> usize {
        self.first_unlocked_write.unwrap_or(self.first_write)
    }
}

/// A row write of one flow, for the write-race checks.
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

/// An event published outside a writing transaction (see `Verifier::collect_loose_spawns`),
/// directly or `via` a callee.
struct LooseSpawn {
    event: String,
    via: Option<String>,
    loc: SrcLoc,
}

/// What a saga's success path commits (see `Verifier::success_path_writes`).
#[derive(Default)]
struct SuccessWrites {
    rows: Vec<String>,
    created_types: Vec<usize>,
}

fn push_unique<T: PartialEq>(list: &mut Vec<T>, item: T) {
    if !list.contains(&item) {
        list.push(item);
    }
}

/// A `delete` inside one commit unit and where it sits in it.
struct DeleteSite {
    res: usize,
    /// The deleted row's name; `None` for `delete R by(key)`.
    row: Option<String>,
    loc: SrcLoc,
    at: summary::PathPosition,
}

/// The deletes and cascades of one commit unit.
struct CommitUnitDeletes {
    deletes: Vec<DeleteSite>,
    cascades: Vec<summary::CascadeSite>,
}

/// One lock held by an enclosing `tx`: a row variable, or the whole table when `row` is `None`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct HeldLock {
    res: usize,
    row: Option<String>,
}

#[derive(Clone, PartialEq, Eq)]
enum LockEventKind {
    /// A lock of the second resource is taken while one of the first is held.
    Order(usize, usize),
    /// A row (or the table) of this resource is taken while another row of it is held.
    SameTypeNested(usize),
    /// A `locks(...)` name the verifier could not resolve (never silently skipped).
    Unresolved(String),
}

/// A lock acquisition seen in a flow; `via` is the call path (` -> A -> B`) it was reached through.
#[derive(Clone)]
struct LockEvent {
    kind: LockEventKind,
    via: String,
    loc: SrcLoc,
}

/// Traversal state for lock-order collection, shared across all flows.
#[derive(Default)]
struct LockWalk {
    /// The flow and the actions being followed through calls (cycle guard).
    call_stack: Vec<String>,
    /// Lock events of a callee entered with a given held set (see `callee_lock_events`).
    memo: std::collections::HashMap<(String, Vec<HeldLock>), Vec<LockEvent>>,
    /// Set when the current summary was cut short by a call cycle.
    cut_by_cycle: bool,
}

/// Program-order state for the TOCTOU scan: every row whose state the flow has checked, with
/// the first remote call made since its latest check (`None` while the check is fresh).
#[derive(Clone, Default, PartialEq)]
struct StateChecks {
    rows: std::collections::BTreeMap<String, Option<String>>,
}

/// Output and loop memo of one flow's TOCTOU scan (see `scan_loop_stale_checks`).
#[derive(Default)]
struct StaleCheckScan {
    out: Vec<StaleWrite>,
    /// Per loop statement: the entry state its body was last scanned to a fixpoint with.
    loop_entries: std::collections::HashMap<(usize, usize, usize), StateChecks>,
}

/// A hashable form of a source location.
fn loc_key(loc: SrcLoc) -> (usize, usize, usize) {
    (loc.file, loc.line, loc.col)
}

impl StateChecks {
    fn check(&mut self, var: &str) {
        self.rows.insert(var.to_string(), None);
    }

    /// The variable is bound to a new row: earlier checks were about another row.
    fn forget(&mut self, var: &str) {
        self.rows.remove(var);
    }

    fn yield_at(&mut self, callee: &str) {
        for stale in self.rows.values_mut() {
            stale.get_or_insert_with(|| callee.to_string());
        }
    }

    fn stale_since(&self, var: &str) -> Option<String> {
        self.rows.get(var).cloned().flatten()
    }

    /// Joins the state of another path: a check is stale if it is stale (or only made) on either.
    fn merge(&mut self, other: &StateChecks) {
        for (var, stale) in &other.rows {
            let mine = self.rows.entry(var.clone()).or_insert_with(|| stale.clone());
            if mine.is_none() {
                *mine = stale.clone();
            }
        }
    }
}

/// A write to `var` after `yield_call` made its state check stale; `via_call` when the write
/// happens inside a callee the row is passed to.
struct StaleWrite {
    var: String,
    yield_call: String,
    via_call: Option<String>,
    loc: SrcLoc,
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
