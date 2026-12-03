//! Checks built on symbolic flow execution (see `symexec`): unbounded invariant preservation,
//! dead `if` branches, natural idempotency and the liveness transition graph.

use super::symexec::{fmt_row_snapshot, fmt_value, state_name, val_equal, Flow, RowRule, SymExec, SymRow};
use super::{json_escape_str, Val, Verifier};
use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, Model, SatResult, Solver};

/// The single place these checks ask the solver for a model.
fn solve(solver: &Solver) -> SatResult {
    solver.check_sat()
}

/// A query the solver could not decide: reported instead of being read as SAT or UNSAT.
fn inconclusive(flow: &Flow, loc: SrcLoc, check: &str) -> PendingFinding {
    PendingFinding {
        kind: "INCONCLUSIVE",
        subject: flow.subject.clone(),
        branch: flow.branch.clone(),
        loc,
        message: format!(
            "The SMT solver could not decide the {} check (search budget exhausted or integer arithmetic overflow); the result is unknown, not proven.",
            check
        ),
        counterexample: "null".to_string(),
    }
}

struct PendingFinding {
    kind: &'static str,
    subject: String,
    branch: String,
    loc: SrcLoc,
    message: String,
    counterexample: String,
}

impl<'a> Verifier<'a> {
    /// Rules of the form `forall v: R => body(v)` whose body only reads `v`.
    pub(super) fn row_rules(&self) -> Vec<RowRule> {
        let mut out = Vec::new();
        for rule in &self.spec.rules {
            if let ExprKind::Quant { is_forall: true, var_name, res_idx: Some(ridx), body, .. } = &rule.body.kind {
                if Self::is_pure_single_res_expr(body, var_name) {
                    out.push(RowRule {
                        name: rule.name.clone(),
                        var: var_name.clone(),
                        ridx: *ridx,
                        body: (**body).clone(),
                    });
                }
            }
        }
        out
    }

    /// Every non-empty action branch and event handler.
    pub(super) fn collect_flows(&self) -> Vec<Flow> {
        let mut flows = Vec::new();
        for act in &self.spec.actions {
            for br in act.branches.iter().filter(|b| !b.body.is_empty()) {
                flows.push(Flow {
                    subject: act.name.clone(),
                    branch: Self::branch_label(br),
                    params: act.params.clone(),
                    entry_state: None,
                    body: br.body.clone(),
                });
            }
        }
        for ev in &self.spec.events {
            for h in ev.handlers.iter().filter(|h| !h.body.is_empty()) {
                flows.push(Self::event_handler_flow(ev, h));
            }
        }
        flows
    }

    pub(super) fn event_handler_flow(ev: &EventDecl, h: &EventHandler) -> Flow {
        let primary = Self::event_primary_param(ev).map(|(name, _)| name);
        Flow {
            subject: ev.name.clone(),
            branch: format!("on {}", h.state_name),
            params: ev.params.clone(),
            entry_state: primary.zip(h.state_idx),
            body: h.body.clone(),
        }
    }

    pub(super) fn branch_label(br: &Branch) -> String {
        match &br.subcode {
            Some(sc) => format!("on {}(\"{}\")", br.category.as_str(), sc),
            None => format!("on {}", br.category.as_str()),
        }
    }

    fn report_pending(&mut self, findings: Vec<PendingFinding>) {
        for f in findings {
            self.report(f.kind, &f.subject, Some(&f.branch), f.loc, &f.message, Some(f.counterexample));
        }
    }

    /* ---- Check 5: Unbounded inductive invariant preservation ---- */

    /// For every row a flow writes or creates: from any pre-state satisfying the row rules,
    /// can the flow complete (all `assume`s hold on the taken path) and leave the row violating one?
    pub(super) fn verify_inductive_invariants(&mut self) {
        let rules = self.row_rules();
        if rules.is_empty() {
            return;
        }
        let mut findings = Vec::new();
        for flow in self.collect_flows() {
            let mut ex = SymExec::new(self, &rules);
            ex.run(&flow);
            if ex.saw_nonlinear {
                self.nonlinear_seen.set(true);
                continue;
            }
            ex.assert_all_assumptions();
            for row in 0..ex.rows.len() {
                let Some(last_write) = ex.writes.iter().rev().find(|w| w.row == row).map(|w| w.loc) else {
                    continue;
                };
                let ridx = ex.rows[row].ridx;
                for rule in rules.iter().filter(|r| r.ridx == ridx) {
                    let post_holds = ex.eval_rule_on_row(rule, row);
                    ex.solver.push();
                    ex.solver.assert(ex.rows[row].alive.clone());
                    ex.solver.assert(BoolExpr::not(post_holds));
                    let result = solve(&ex.solver);
                    ex.solver.pop();
                    match result {
                        SatResult::Sat(m) => {
                            findings.push(self.invariant_finding(&flow, rule, &ex, row, last_write, &m))
                        }
                        SatResult::Unknown => findings.push(inconclusive(&flow, last_write, "invariant preservation")),
                        SatResult::Unsat => {}
                    }
                }
            }
        }
        self.report_pending(findings);
    }

    fn invariant_finding(
        &self,
        flow: &Flow,
        rule: &RowRule,
        ex: &SymExec,
        row: usize,
        loc: SrcLoc,
        m: &Model,
    ) -> PendingFinding {
        let sym_row = &ex.rows[row];
        let res = &self.spec.resources[sym_row.ridx];
        let (message, pre) = if sym_row.created {
            (
                format!(
                    "Unbounded inductive check failed: '{}' can create a '{}' violating rule '{}'. Fix the initial values or add a guard (`assume` / `if`).",
                    flow.subject, res.name, rule.name
                ),
                "null".to_string(),
            )
        } else {
            (
                format!(
                    "Unbounded inductive check failed: '{}' can transition '{}' from a valid pre-state into a post-state violating rule '{}'. Add a guard (`assume` / `if`) or fix the mutation.",
                    flow.subject, res.name, rule.name
                ),
                fmt_row_snapshot(m, res, &ex.pre_rows[row]),
            )
        };
        PendingFinding {
            kind: "INVARIANT_VIOLATION",
            subject: flow.subject.clone(),
            branch: flow.branch.clone(),
            loc,
            message,
            counterexample: format!(
                "{{\"rule\":{},\"resource\":{},\"row\":{},\"pre\":{},\"post\":{}}}",
                json_escape_str(&rule.name),
                json_escape_str(&res.name),
                json_escape_str(&sym_row.name),
                pre,
                fmt_row_snapshot(m, res, sym_row)
            ),
        }
    }

    /* ---- Check 10b: Dead `if` branches ---- */

    /// An `if` arm is dead when no valid pre-state satisfying the earlier `assume`s reaches it.
    pub(super) fn verify_dead_branches(&mut self) {
        let rules = self.row_rules();
        let mut findings = Vec::new();
        for flow in self.collect_flows() {
            let mut ex = SymExec::new(self, &rules);
            ex.run(&flow);
            if ex.saw_nonlinear {
                self.nonlinear_seen.set(true);
                continue;
            }
            for point in std::mem::take(&mut ex.if_points) {
                let mut undecided = false;
                let mut arm_reachable = |cond: BoolExpr| {
                    ex.solver.push();
                    for a in ex.assumptions[..point.assumptions_len].to_vec() {
                        ex.solver.assert(a);
                    }
                    ex.solver.assert(point.guard.clone());
                    ex.solver.assert(cond);
                    // Unknown counts as reachable: a branch is only called dead with a proof.
                    let reachable = match solve(&ex.solver) {
                        SatResult::Sat(_) => true,
                        SatResult::Unsat => false,
                        SatResult::Unknown => {
                            undecided = true;
                            true
                        }
                    };
                    ex.solver.pop();
                    reachable
                };
                let then_live = arm_reachable(point.cond.clone());
                let else_live = arm_reachable(BoolExpr::not(point.cond.clone()));
                if undecided {
                    findings.push(inconclusive(&flow, point.loc, "dead branch"));
                }
                if !then_live && !else_live {
                    // The whole `if` is unreachable; that is reported at the enclosing branch.
                    continue;
                }
                let dead_arm = if !then_live && !point.then_empty {
                    Some(("then", "Unreachable `if` branch: condition is always `false` under global rules and prior `assume` guards.", "condition unsatisfiable"))
                } else if !else_live && !point.else_empty {
                    Some(("else", "Unreachable `else` branch: `if` condition is always `true` under global rules and prior `assume` guards.", "negated condition unsatisfiable"))
                } else {
                    None
                };
                if let Some((arm, message, reason)) = dead_arm {
                    findings.push(PendingFinding {
                        kind: "DEAD_BRANCH",
                        subject: flow.subject.clone(),
                        branch: flow.branch.clone(),
                        loc: point.loc,
                        message: message.to_string(),
                        counterexample: format!("{{\"branch\":\"{}\",\"reason\":\"{}\"}}", arm, reason),
                    });
                }
            }
        }
        self.report_pending(findings);
    }

    /* ---- Check 4: Natural idempotency (no key) ---- */

    /// Runs the body twice on the same rows and inputs; any written field or state that can
    /// differ between the first and the second run makes the flow non-idempotent.
    pub(super) fn check_flow_idempotency(&mut self, flow: &Flow) {
        let rules = self.row_rules();
        let mut ex = SymExec::new(self, &rules);
        ex.run(flow);
        let after_first: Vec<SymRow> = ex.rows.clone();
        let mut written: Vec<(usize, Option<usize>, SrcLoc)> = Vec::new();
        for w in &ex.writes {
            match written.iter_mut().find(|(r, f, _)| *r == w.row && *f == w.field) {
                Some(entry) => entry.2 = w.loc,
                None => written.push((w.row, w.field, w.loc)),
            }
        }
        ex.run_again(flow);
        if ex.saw_nonlinear {
            self.nonlinear_seen.set(true);
            return;
        }
        ex.assert_all_assumptions();

        let mut findings = Vec::new();
        for (row, field, loc) in written {
            // A duplicate `create` is reported separately (NON_IDEMPOTENT_MUTATION on the create).
            if after_first[row].created {
                continue;
            }
            let (Some(once), Some(twice)) = (row_value(&after_first[row], field), row_value(&ex.rows[row], field))
            else {
                continue;
            };
            ex.solver.push();
            ex.solver.assert(BoolExpr::not(val_equal(&once, &twice)));
            let result = solve(&ex.solver);
            ex.solver.pop();
            let m = match result {
                SatResult::Sat(m) => m,
                SatResult::Unsat => continue,
                SatResult::Unknown => {
                    findings.push(inconclusive(flow, loc, "idempotency"));
                    continue;
                }
            };

            let res = &self.spec.resources[after_first[row].ridx];
            let field_name = field.map_or("state", |f| res.fields[f].name.as_str());
            let show = |val: &Val| match (field, val) {
                (None, Val::Int(st)) => json_escape_str(&state_name(&m, res, st)),
                _ => fmt_value(&m, val),
            };
            let initial = row_value(&ex.pre_rows[row], field).map(|v| show(&v)).unwrap_or_default();
            let target = format!("{}.{}", after_first[row].name, field_name);
            findings.push(PendingFinding {
                kind: "NON_IDEMPOTENT_MUTATION",
                subject: flow.subject.clone(),
                branch: flow.branch.clone(),
                loc,
                message: format!(
                    "Declared `idempotent`, but mutating '{}' changes state on duplicate execution (f(f(x)) != f(x)).",
                    target
                ),
                counterexample: format!(
                    "{{\"target\":{},\"initial\":{},\"after_1st_run\":{},\"after_2nd_run\":{}}}",
                    json_escape_str(&target),
                    initial,
                    show(&once),
                    show(&twice)
                ),
            });
        }
        self.report_pending(findings);
    }

    /* ---- Check 6c: Liveness transition graph ---- */

    /// `edges[ridx]` holds every `(from, to)` state transition some flow can perform, honouring
    /// `assume`/`if` guards and event handler states (only for resources with liveness rules).
    pub(super) fn liveness_transition_edges(&self) -> Vec<Vec<(usize, usize)>> {
        let mut edges: Vec<Vec<(usize, usize)>> = vec![Vec::new(); self.spec.resources.len()];
        let watched: Vec<usize> = self.spec.liveness.iter().filter_map(|l| l.res_idx).collect();
        if watched.is_empty() {
            return edges;
        }
        let rules = self.row_rules();
        for flow in self.collect_flows() {
            let mut ex = SymExec::new(self, &rules);
            ex.run(&flow);
            // Unknown products only add transitions (never a spurious trap), but say so.
            if ex.saw_nonlinear {
                self.nonlinear_seen.set(true);
            }
            ex.assert_all_assumptions();
            for w in std::mem::take(&mut ex.state_writes) {
                let ridx = ex.rows[w.row].ridx;
                if !watched.contains(&ridx) {
                    continue;
                }
                let n_states = self.spec.resources[ridx].states.len();
                for from in 0..n_states {
                    for to in 0..n_states {
                        let fixed_target = w.after.terms.is_empty() && w.after.constant != to as i64;
                        if from == to || fixed_target || edges[ridx].contains(&(from, to)) {
                            continue;
                        }
                        ex.solver.push();
                        ex.solver.assert(w.guard.clone());
                        ex.solver.assert(BoolExpr::eq_lin(&w.before, &LinExpr::constant(from as i64)));
                        ex.solver.assert(BoolExpr::eq_lin(&w.after, &LinExpr::constant(to as i64)));
                        match solve(&ex.solver) {
                            SatResult::Sat(_) => edges[ridx].push((from, to)),
                            SatResult::Unsat => {}
                            // An undecided edge may or may not exist: keep it (no spurious trap)
                            // and flag the run so liveness results are not reported as proven.
                            SatResult::Unknown => {
                                edges[ridx].push((from, to));
                                self.liveness_undecided.set(true);
                            }
                        }
                        ex.solver.pop();
                    }
                }
            }
        }
        edges
    }
}

fn row_value(row: &SymRow, field: Option<usize>) -> Option<Val> {
    match field {
        None => row.state.clone().map(Val::Int),
        Some(f) => row.fields.get(f).cloned(),
    }
}
