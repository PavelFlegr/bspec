//! Formal verifier coordinator and shared specification-level state.
//!
//! Individual verification passes live in focused submodules under `src/verify/`:
//! - `bounded`: Checks 1–3 (rule satisfiability, actions/permissions, events, call/spawn cycles)
//!   plus exact 256-bit model evaluation
//! - `concurrency`: Check 4 (idempotency, transactional boundaries, key propagation, write races)
//! - `flow_checks` & `symexec`: Check 4 natural idempotency, Check 5 unbounded inductive
//!   invariants, Check 6c liveness transition extraction, and Check 10b dead `if` branches
//! - `toctou`: Check 6a/6b/6c (TOCTOU interleavings and TLA+-style liveness graph BFS)
//! - `queries`: Check 7 (B-tree index coverage) and Check 9 (timeouts, retry storms, N+1 loops)
//! - `locks`: Check 8 (lock-order deadlocks, dual-write outbox, dangling refs, callee faults)
//! - `sagas`: Check 10a/10d (saga partial-failure compensation and PII egress)
//! - `deputy`: Check 10c (confused-deputy / privilege-escalation verification)
//! - `summary`: Whole-flow fixpoint effect, cascade, critical-path, and egress summaries

use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, SatResult, Solver};

mod bounded;
mod concurrency;
mod deputy;
mod flow_checks;
mod locks;
mod queries;
mod sagas;
mod summary;
mod symexec;
mod toctou;

pub(self) use bounded::{Env, ResVars, Val};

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
    /// Some liveness transition query came back Unknown (edge kept in `may`, result not proven).
    liveness_undecided: std::cell::Cell<bool>,
    collected: Vec<VerifyFinding>,
    /// Checks stop being started once this passes (see `verify_spec_collect_until`).
    deadline: Option<std::time::Instant>,
    stopped_at_deadline: bool,
    /// What every action and event does, through calls and spawns.
    summary: std::rc::Rc<summary::SpecSummary>,
    /// What a `call` of each action may change, for symbolic execution (built on first use).
    call_effects: std::cell::OnceCell<std::rc::Rc<Vec<symexec::BodyEffects>>>,
    /// `classify_row_writes(owner, false)`, computed once per flow.
    permission_free_writes: std::collections::HashMap<deputy::FlowOwner, Vec<deputy::RowWrite>>,
    /// Per action: whether a run of it that returns `Ok` passes a commit point.
    commits_before_ok: std::cell::OnceCell<Vec<bool>>,
}

/// Verifies a resolved, sema-checked spec and returns its findings.
pub fn verify_spec_collect(_filename: &str, spec: &Spec, mut opts: VerifyOptions) -> Vec<VerifyFinding> {
    opts.scope = opts.scope.clamp(2, 8);
    let expanded;
    let effective = if spec.functions.is_empty() {
        spec
    } else {
        expanded = {
            let mut s = spec.clone();
            crate::layers::expand_fn_calls(&mut s);
            s
        };
        &expanded
    };
    let mut v = Verifier::new(effective, opts, None);
    v.run();
    v.collected
}

/// `verify_spec_collect` with a time budget, for callers that must stay responsive (the web
/// studio). Returns the findings so far and whether every check ran.
pub fn verify_spec_collect_until(
    spec: &Spec,
    mut opts: VerifyOptions,
    deadline: std::time::Instant,
) -> (Vec<VerifyFinding>, bool) {
    opts.scope = opts.scope.clamp(2, 8);
    let expanded;
    let effective = if spec.functions.is_empty() {
        spec
    } else {
        expanded = {
            let mut s = spec.clone();
            crate::layers::expand_fn_calls(&mut s);
            s
        };
        &expanded
    };
    let mut v = Verifier::new(effective, opts, Some(deadline));
    v.run();
    (v.collected, !v.stopped_at_deadline)
}

/// Whether the rules `rule_indices` of `spec` can hold together in a state with at least one
/// row of every resource at bounded `scope`. If `budget` is given, consumes one query from it
/// and returns `None` once the budget reaches zero.
pub fn rules_satisfiable_at_scope(
    spec: &Spec,
    rule_indices: &[usize],
    budget: Option<&std::cell::Cell<usize>>,
    scope: usize,
) -> Option<bool> {
    if let Some(left) = budget {
        let next = left.get().checked_sub(1)?;
        left.set(next);
    }
    let mut v = Verifier::without_flows(spec, VerifyOptions { scope: scope.clamp(2, 8), json_mode: false });
    let rule_exprs: Vec<BoolExpr> = rule_indices.iter().map(|&i| v.eval_rule(i)).collect();
    match v.rules_hold_in_nonempty_state(&rule_exprs) {
        SatResult::Sat(_) => Some(true),
        SatResult::Unsat => Some(false),
        SatResult::Unknown => None,
    }
}

/// Whether no actor can pass the permissions of action `action_idx` (only permission `only`,
/// if given) under the rules `rule_idxs` of `spec` alone. `None` when the solver gave up.
pub fn permission_dead_under(
    spec: &Spec,
    action_idx: usize,
    only: Option<usize>,
    rule_idxs: &[usize],
    scope: usize,
) -> Option<bool> {
    let base_scope = scope.clamp(2, 8);
    let effective_scope = Verifier::perm_needed_scope(spec, action_idx, base_scope);
    let mut v = Verifier::without_flows(spec, VerifyOptions { scope: effective_scope, json_mode: false });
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
        let mut v = Self::with_rc_summary(
            spec,
            VerifyOptions { scope: opts.scope.clamp(2, 8), ..opts },
            std::rc::Rc::new(summary::SpecSummary::build(spec, deadline)),
        );
        v.deadline = deadline;
        v
    }

    /// A verifier for questions about rules or permissions only: it skips summarizing the flows.
    fn without_flows(spec: &'a Spec, opts: VerifyOptions) -> Self {
        Self::with_rc_summary(
            spec,
            VerifyOptions { scope: opts.scope.clamp(2, 16), ..opts },
            std::rc::Rc::new(summary::SpecSummary::build(&Spec::default(), None)),
        )
    }

    /// Builds a wider-scope flow-free verifier (up to 16 row slots per resource) with the
    /// satisfiable rule prefix asserted, so permission checks referencing more distinct rows than
    /// `--scope` are not refuted by pigeonhole bounds.
    pub(self) fn with_permission_scope(&self, scope: usize) -> Self {
        let mut v = Self::without_flows(
            self.spec,
            VerifyOptions { scope: scope.clamp(2, 16), json_mode: self.opts.json_mode },
        );
        v.deadline = self.deadline;
        v.stopped_at_deadline = self.stopped_at_deadline;
        let rule_exprs: Vec<BoolExpr> = (0..v.spec.rules.len()).map(|i| v.eval_rule(i)).collect();
        let prefix = v.satisfiable_rule_prefix(&rule_exprs);
        for rule_expr in &rule_exprs[..prefix] {
            v.solver.assert(rule_expr.clone());
        }
        v
    }

    pub(self) fn absorb_wide_flags(&mut self, wide: &Verifier<'a>) {
        self.stopped_at_deadline |= wide.stopped_at_deadline;
        if wide.nonlinear_seen.get() {
            self.nonlinear_seen.set(true);
        }
    }

    /// Builds a wider-scope verifier (up to 16 row slots per resource) sharing `self.summary`,
    /// so flows binding more distinct rows than `--scope` are not refuted by pigeonhole bounds.
    pub(self) fn with_deputy_scope(&self, scope: usize) -> Self {
        let mut v = Self::with_rc_summary(
            self.spec,
            VerifyOptions { scope: scope.clamp(2, 16), json_mode: self.opts.json_mode },
            std::rc::Rc::clone(&self.summary),
        );
        v.deadline = self.deadline;
        v.stopped_at_deadline = self.stopped_at_deadline;
        let rule_exprs: Vec<BoolExpr> = (0..v.spec.rules.len()).map(|i| v.eval_rule(i)).collect();
        let prefix = v.satisfiable_rule_prefix(&rule_exprs);
        for rule_expr in &rule_exprs[..prefix] {
            v.solver.assert(rule_expr.clone());
        }
        v
    }

    fn with_rc_summary(spec: &'a Spec, opts: VerifyOptions, summary: std::rc::Rc<summary::SpecSummary>) -> Self {
        let mut solver = Solver::new();
        let scope = opts.scope;
        // Slots `0..scope` are generic actors; slots `scope..scope+systems.len()` are named systems.
        let actor_count = scope + spec.systems.len();

        let mut pre = Vec::with_capacity(spec.resources.len());
        for r in &spec.resources {
            pre.push(Self::alloc_res_vars(&mut solver, r, scope, actor_count));
        }

        // Referential integrity: every live row's `ref B` field points at a live `B`
        // row (`exists_A[i] && a[i].f == j => exists_B[j]`), so global `forall b: B` rules hold
        // on referenced rows in rule consistency, permission, deputy, and event reachability checks.
        for (a_idx, r) in spec.resources.iter().enumerate() {
            for (f_idx, f) in r.fields.iter().enumerate() {
                let ValueType::Resource { res_idx: Some(b_idx), .. } = f.ty else { continue };
                for i in 0..scope {
                    let Val::Int(ref target_slot) = pre[a_idx].fields[f_idx][i] else { continue };
                    for j in 0..scope {
                        let premise = BoolExpr::and(vec![
                            pre[a_idx].exists[i].clone(),
                            BoolExpr::eq_lin(target_slot, &LinExpr::constant(j as i64)),
                        ]);
                        solver.assert(BoolExpr::implies(premise, pre[b_idx].exists[j].clone()));
                    }
                }
            }
        }

        let mut actor_in_group = Vec::with_capacity(spec.groups.len());
        for _ in 0..spec.groups.len() {
            let slots: Vec<usize> = (0..actor_count).map(|_| solver.fresh_bool()).collect();
            actor_in_group.push(slots);
        }

        let mut group_idx: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
        for (i, g) in spec.groups.iter().enumerate() {
            group_idx.entry(g.name.as_str()).or_insert(i);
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
            summary,
            call_effects: std::cell::OnceCell::new(),
            permission_free_writes: std::collections::HashMap::new(),
            commits_before_ok: std::cell::OnceCell::new(),
        }
    }

    fn out_of_time(&mut self) -> bool {
        if !self.stopped_at_deadline
            && (crate::smt::cancellation::should_stop()
                || self.deadline.is_some_and(|d| std::time::Instant::now() >= d))
        {
            self.stopped_at_deadline = true;
        }
        self.stopped_at_deadline
    }

    fn run(&mut self) {
        if self.out_of_time() {
            return;
        }
        // Check 1: Rule satisfiability. Only assert the consistent prefix so a contradictory
        // rule does not make `self.solver` vacuously Unsat for subsequent permission/event checks.
        let rule_exprs: Vec<BoolExpr> = (0..self.spec.rules.len()).map(|i| self.eval_rule(i)).collect();
        let consistent_prefix = self.check_rules_satisfiable(&rule_exprs);
        for rule_expr in &rule_exprs[..consistent_prefix] {
            self.solver.assert(rule_expr.clone());
        }

        // Check 2: Actions & action call cycles.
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

        // Check 3: Events & event spawn cycles.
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

        // Check 4: Idempotency & Race Conditions.
        if self.out_of_time() {
            return;
        }
        self.verify_idempotency_and_races();

        // Check 5: Unbounded Inductive Invariant Preservation.
        if self.out_of_time() {
            return;
        }
        self.verify_inductive_invariants();

        // Check 6: Multi-Step Concurrent Interleavings (TOCTOU) & Liveness (~>).
        if self.out_of_time() {
            return;
        }
        self.verify_interleavings_and_liveness();

        // Check 7: Column Indexing & Slow-Read Detection.
        if self.out_of_time() {
            return;
        }
        self.verify_indexes_and_reads();

        // Check 8: Production Reliability (locks, outbox, dangling refs, callee faults).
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

    pub(self) fn event_primary_param(ev: &EventDecl) -> Option<(String, usize)> {
        ev.params.iter().find_map(|p| match p.ty {
            ValueType::Resource { res_idx: Some(r), .. } => Some((p.name.clone(), r)),
            _ => None,
        })
    }

    pub(self) fn param_cells_written(&self, callee: &str, param_idx: usize) -> Vec<symexec::Cell> {
        let Some(callee) = self.summary.action_named(self.spec, callee) else { return Vec::new() };
        callee
            .writes
            .iter()
            .filter(|(row, _)| *row == summary::RowRef::Param(param_idx))
            .map(|&(_, cell)| cell)
            .collect()
    }

    pub(self) fn row_var_bindings(&self, params: &[ParamDecl], stmts: &[Stmt]) -> Vec<(String, usize)> {
        summary::flow_row_vars(self.spec, params, stmts)
    }

    pub(self) fn row_var_res(rows: &[(String, usize)], name: &str) -> Option<usize> {
        rows.iter().rev().find(|(v, _)| v == name).map(|&(_, ridx)| ridx)
    }

    pub(self) fn row_var_res_name(&self, rows: &[(String, usize)], name: &str) -> String {
        match Self::row_var_res(rows, name) {
            Some(ridx) => self.spec.resources[ridx].name.clone(),
            None => name.to_string(),
        }
    }

    pub(self) fn expr_mentions_ident(e: &Expr, target: &str) -> bool {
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

    pub(self) fn expr_reads_field(e: &Expr, target: &str, field: &str) -> bool {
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

    pub(self) fn stmts_have_tx_write(stmts: &[Stmt]) -> bool {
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

pub(self) fn push_unique<T: PartialEq>(list: &mut Vec<T>, item: T) {
    if !list.contains(&item) {
        list.push(item);
    }
}

pub(self) fn nested_blocks(st: &Stmt) -> Vec<&[Stmt]> {
    match &st.kind {
        StmtKind::If { then_body, else_body, .. } => vec![then_body, else_body],
        StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => vec![body],
        StmtKind::Call { handlers, .. } | StmtKind::LetCall { handlers, .. } => {
            handlers.iter().map(|h| h.body.as_slice()).collect()
        }
        _ => Vec::new(),
    }
}

pub(self) fn walk_stmts<'s>(stmts: &'s [Stmt], visit: &mut impl FnMut(&'s Stmt)) {
    for st in stmts {
        visit(st);
        for block in nested_blocks(st) {
            walk_stmts(block, visit);
        }
    }
}

pub(self) fn block_always_returns(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|st| match &st.kind {
        StmtKind::Return { .. } | StmtKind::ReturnQuery { .. } => true,
        StmtKind::Tx { body, .. } => block_always_returns(body),
        StmtKind::If { then_body, else_body, .. } => block_always_returns(then_body) && block_always_returns(else_body),
        _ => false,
    })
}

/// Rotates a simple cycle's vertices (without the repeated closing vertex) so its smallest
/// vertex index comes first, preserving edge direction.
pub(self) fn canonical_cycle_key(nodes: &[usize]) -> Vec<usize> {
    let Some((min_pos, _)) = nodes.iter().enumerate().min_by_key(|&(_, &v)| v) else {
        return Vec::new();
    };
    let mut key = Vec::with_capacity(nodes.len());
    key.extend_from_slice(&nodes[min_pos..]);
    key.extend_from_slice(&nodes[..min_pos]);
    key
}

/// Collects elementary cycles across all components of `adj` (canonicalized with each cycle's
/// smallest vertex first and deduplicated), bounded by `MAX_CYCLES` and `MAX_STEPS` so dense
/// cyclic graphs stay instantaneous while vertices visited on an earlier DFS branch never hide
/// elementary cycles through later paths (`0 -> 2 -> 1 -> 0` alongside `0 -> 1 -> 0`).
pub(self) fn collect_all_cycles(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const MAX_CYCLES: usize = 64;
    const MAX_STEPS: usize = 10_000;

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        start: usize,
        u: usize,
        adj: &[Vec<usize>],
        can_reach_start: &[bool],
        on_stack: &mut [bool],
        stack: &mut Vec<usize>,
        seen: &mut std::collections::HashSet<Vec<usize>>,
        out: &mut Vec<Vec<usize>>,
        steps: &mut usize,
    ) {
        if out.len() >= MAX_CYCLES || *steps >= MAX_STEPS {
            return;
        }
        on_stack[u] = true;
        stack.push(u);
        for &v in &adj[u] {
            *steps += 1;
            if *steps >= MAX_STEPS || out.len() >= MAX_CYCLES {
                break;
            }
            if v == start {
                let key = canonical_cycle_key(stack);
                if seen.insert(key) {
                    let mut cyc = stack.clone();
                    cyc.push(start);
                    out.push(cyc);
                }
            } else if v > start && !on_stack[v] && can_reach_start[v] {
                dfs(start, v, adj, can_reach_start, on_stack, stack, seen, out, steps);
            }
        }
        stack.pop();
        on_stack[u] = false;
    }

    let n = adj.len();
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, nexts) in adj.iter().enumerate() {
        for &v in nexts {
            if v < n {
                rev[v].push(u);
            }
        }
    }

    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut out = Vec::new();
    let mut steps = 0usize;
    let mut queue = std::collections::VecDeque::new();

    for start in 0..n {
        if out.len() >= MAX_CYCLES || steps >= MAX_STEPS {
            break;
        }
        // Reverse-BFS within `{v >= start}` so the DFS only enters vertices that actually have
        // a directed path back to `start`.
        let mut can_reach = vec![false; n];
        can_reach[start] = true;
        queue.clear();
        queue.push_back(start);
        while let Some(cur) = queue.pop_front() {
            for &prev in &rev[cur] {
                if prev >= start && !can_reach[prev] {
                    can_reach[prev] = true;
                    queue.push_back(prev);
                }
            }
        }
        if adj[start].iter().any(|&v| v >= start && can_reach[v]) {
            dfs(start, start, adj, &can_reach, &mut on_stack, &mut stack, &mut seen, &mut out, &mut steps);
        }
    }
    out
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
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rules_satisfiable_at_scope_honors_budget_and_catches_ref_contradiction() {
        let src = r#"
subsystem S
layer test
resource B { val: int }
resource A { b: ref B }
rule R_B { forall b: B => b.val >= 0 }
rule R_A { forall a: A => a.b.val < 0 }
"#;
        let mut spec = Spec::default();
        crate::parser::parse_into_spec("<test>", src, &mut spec).expect("parse");
        crate::layers::resolve_layers("<test>", &mut spec, None).expect("resolve");
        crate::sema::sema_check("<test>", &mut spec).expect("sema");

        let budget = std::cell::Cell::new(2);
        assert_eq!(rules_satisfiable_at_scope(&spec, &[0], Some(&budget), 2), Some(true));
        assert_eq!(budget.get(), 1);
        assert_eq!(rules_satisfiable_at_scope(&spec, &[0, 1], Some(&budget), 2), Some(false));
        assert_eq!(budget.get(), 0);
        // Exhausted budget returns `None` immediately without running a query.
        assert_eq!(rules_satisfiable_at_scope(&spec, &[0], Some(&budget), 2), None);
    }

    #[test]
    fn collect_all_cycles_finds_overlapping_elementary_cycles() {
        // `0 -> 1 -> 0` and `0 -> 2 -> 1 -> 0` share vertex `1`; an earlier DFS finishing `1`
        // must not hide `0 -> 2 -> 1 -> 0`.
        let adj = vec![vec![1, 2], vec![0], vec![1]];
        let cycles = collect_all_cycles(&adj);
        assert_eq!(cycles, vec![vec![0, 1, 0], vec![0, 2, 1, 0]]);
    }
}
