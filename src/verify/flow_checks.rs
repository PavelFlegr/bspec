//! Checks built on symbolic flow execution (see `symexec`): unbounded invariant preservation,
//! dead `if` branches, natural idempotency and the liveness transition graph.

use super::symexec::{
    collect_read_types, fmt_row_snapshot, fmt_value, state_name, val_equal, Cell, Checkpoint, EventDispatch, Flow,
    Hypotheses, InvariantRule, RuleCheck, SymExec,
};
use super::{json_escape_str, Val, Verifier};
use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, Model, SatResult};

/// A query the solver could not decide: reported instead of being read as SAT or UNSAT.
/// `check` names what was undecided ("dead branch check", "invariant preservation check of
/// rule 'R'").
fn inconclusive(flow: &Flow, loc: SrcLoc, check: &str) -> PendingFinding {
    PendingFinding {
        kind: "INCONCLUSIVE",
        subject: flow.subject.clone(),
        branch: flow.branch.clone(),
        loc,
        message: format!(
            "The SMT solver could not decide the {} (search budget exhausted or integer arithmetic overflow); the result is unknown, not proven.",
            check
        ),
        counterexample: "null".to_string(),
    }
}

/// A check whose counterexample could not be confirmed under the rules of every row it
/// involves (`SymExec::confirm_finding` ran out of rows): reported instead of the finding.
fn inconclusive_rows_cut(flow: &Flow, loc: SrcLoc, check: &str) -> PendingFinding {
    PendingFinding {
        message: format!(
            "The {} found a counterexample, but confirming it needs the rules of more rows than the check binds (rows reached through references); it may be a state the rules forbid, so the result is unknown, not proven.",
            check
        ),
        ..inconclusive(flow, loc, check)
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

pub(super) struct LivenessEdges {
    /// Transitions proven reachable (`SatResult::Sat`): used for forward reachability from `from`.
    pub must: Vec<Vec<(usize, usize)>>,
    /// Transitions not proven unreachable (`Sat` or `Unknown`): used for reverse reachability to `to`.
    pub may: Vec<Vec<(usize, usize)>>,
}

impl<'a> Verifier<'a> {
    /// Every `forall v: R => body` conjunct of a rule (`rule X { A and B }` is `A` and `B`)
    /// whose body has no nested quantifier: these are checked on every flow.
    pub(super) fn invariant_rules(&self) -> Vec<InvariantRule> {
        let mut out = Vec::new();
        for rule in &self.spec.rules {
            for conjunct in rule_conjuncts(&rule.body) {
                if let Some((var, ridx, body)) = checkable_forall(conjunct) {
                    let row_local = reads_only_own_fields(body, var);
                    out.push(InvariantRule::new(&rule.name, var, ridx, body, row_local));
                }
            }
        }
        out
    }

    /// `(rule index, types it reads)` for rules with a conjunct the flow checks cannot encode
    /// (`exists`, nested quantifiers, quantifiers under `or`/`not`/`->`).
    fn unencodable_rules(&self) -> Vec<(usize, Vec<usize>)> {
        let mut out = Vec::new();
        for (rule_idx, rule) in self.spec.rules.iter().enumerate() {
            let mut read_types = Vec::new();
            for conjunct in rule_conjuncts(&rule.body) {
                // Quantifier-free conjuncts cannot read rows: no flow can change them.
                if checkable_forall(conjunct).is_none() && contains_quantifier(conjunct) {
                    collect_read_types(conjunct, &mut read_types);
                }
            }
            if !read_types.is_empty() {
                out.push((rule_idx, read_types));
            }
        }
        out
    }

    /// Every non-empty action branch and event handler, as the statements it runs: the body
    /// plus the header's `calls X` and `spawns X` (`SpecSummary::branch`).
    pub(super) fn collect_flows(&self) -> Vec<Flow> {
        let mut flows = Vec::new();
        for (aidx, act) in self.spec.actions.iter().enumerate() {
            for (bidx, br) in act.branches.iter().enumerate() {
                let stmts = self.summary.branch(aidx, bidx).stmts();
                if stmts.is_empty() {
                    continue;
                }
                flows.push(Flow {
                    subject: act.name.clone(),
                    branch: Self::branch_label(br),
                    params: act.params.clone(),
                    entry_state: None,
                    body: stmts.to_vec(),
                });
            }
        }
        for (eidx, ev) in self.spec.events.iter().enumerate() {
            for hidx in 0..ev.handlers.len() {
                if !self.summary.handler(eidx, hidx).stmts().is_empty() {
                    flows.push(self.event_handler_flow(eidx, hidx));
                }
            }
        }
        flows
    }

    pub(super) fn event_handler_flow(&self, eidx: usize, hidx: usize) -> Flow {
        let ev = &self.spec.events[eidx];
        let h = &ev.handlers[hidx];
        let primary = Self::event_primary_param(ev).map(|(name, _)| name);
        Flow {
            subject: ev.name.clone(),
            branch: format!("on {}", h.state_name),
            params: ev.params.clone(),
            entry_state: primary.zip(h.state_idx),
            body: self.summary.handler(eidx, hidx).stmts().to_vec(),
        }
    }

    pub(super) fn branch_label(br: &Branch) -> String {
        match &br.subcode {
            Some(sc) => format!("on {}(\"{}\")", br.category.as_str(), sc),
            None => format!("on {}", br.category.as_str()),
        }
    }

    /// Reports each finding once: a check repeated on every row a handle may denote fails at
    /// the same place with the same message.
    fn report_pending(&mut self, findings: Vec<PendingFinding>) {
        let mut reported: Vec<(&'static str, String, String, SrcLoc, String)> = Vec::new();
        for f in findings {
            let key = (f.kind, f.subject.clone(), f.branch.clone(), f.loc, f.message.clone());
            if reported.contains(&key) {
                continue;
            }
            reported.push(key);
            self.report(f.kind, &f.subject, Some(&f.branch), f.loc, &f.message, Some(f.counterexample));
        }
    }

    /* ---- Check 5: Unbounded inductive invariant preservation ---- */

    /// From any pre-state satisfying the rules, can a flow reach a commit point (with the
    /// `assume`s made so far holding on the taken path) where some row violates a rule? Loops
    /// are checked per iteration.
    ///
    /// Callees are checked before their callers: a `call` keeps the rules its callee was
    /// proven to preserve (`Hypotheses`). A loop is trusted to keep every rule within its own
    /// flow (its iteration check is the inductive step); where that check fails for a rule,
    /// the flow is run again without assuming the rule across that loop.
    pub(super) fn verify_inductive_invariants(&mut self) {
        let rules = self.invariant_rules();
        let unencodable = self.unencodable_rules();
        if rules.is_empty() && unencodable.is_empty() {
            return;
        }
        let flows = self.collect_flows();
        let mut findings_per_flow: Vec<Vec<PendingFinding>> = flows.iter().map(|_| Vec::new()).collect();
        let mut hypotheses = Hypotheses::default();
        let mut mutated_types = Vec::new();
        for idx in callees_first(&flows) {
            let flow = &flows[idx];
            // Budgeted runs (the studio) stop between flows; what was found so far is reported.
            if self.out_of_time() {
                break;
            }
            let ex = loop {
                let mut ex = SymExec::new(self, &rules);
                ex.check_rules = true;
                ex.hypotheses = Some(std::rc::Rc::new(hypotheses.clone()));
                ex.run(flow);
                if ex.loop_breaks_found.is_empty() || ex.saw_nonlinear {
                    break ex;
                }
                hypotheses.loop_breaks.extend(ex.loop_breaks_found.iter().copied());
            };
            mutated_types.extend(ex.mutated_types.iter().copied());
            let preserved: Vec<bool> = (0..rules.len())
                .map(|r| !ex.saw_nonlinear && ex.rule_checks.iter().all(|c| c.rule != r || matches!(c.result, SatResult::Unsat)))
                .collect();
            match hypotheses.preserved_by_action.get_mut(&flow.subject) {
                Some(all) => all.iter_mut().zip(preserved).for_each(|(a, p)| *a &= p),
                None => {
                    hypotheses.preserved_by_action.insert(flow.subject.clone(), preserved);
                }
            }
            if ex.saw_nonlinear {
                self.nonlinear_seen.set(true);
                continue;
            }
            let mut violations = Vec::new();
            let mut violated: Vec<(&str, SrcLoc)> = Vec::new();
            let mut undecided: Vec<(&str, SrcLoc, bool)> = Vec::new();
            for check in &ex.rule_checks {
                let rule_name = rules[check.rule].name.as_str();
                match &check.result {
                    SatResult::Sat(m) => {
                        violations.push(self.invariant_finding(flow, &rules[check.rule], check, m));
                        violated.push((rule_name, check.loc));
                    }
                    SatResult::Unknown => undecided.push((rule_name, check.loc, check.rules_cut)),
                    SatResult::Unsat => {}
                }
            }
            // A rule already shown broken at a location needs fixing there anyway: another
            // undecided check of the same rule there adds nothing. An undecided check of a
            // different rule stays: the violation says nothing about that rule.
            undecided.retain(|&(rule_name, loc, _)| !violated.contains(&(rule_name, loc)));
            let findings = &mut findings_per_flow[idx];
            findings.extend(violations);
            findings.extend(undecided.into_iter().map(|(rule_name, loc, rules_cut)| {
                let check = format!("invariant preservation check of rule '{}'", rule_name);
                if rules_cut {
                    inconclusive_rows_cut(flow, loc, &check)
                } else {
                    inconclusive(flow, loc, &check)
                }
            }));
        }
        let findings: Vec<PendingFinding> = findings_per_flow.into_iter().flatten().collect();
        self.report_pending(findings);

        // Never pass a rule silently: say which ones these checks could not prove.
        for (rule_idx, read_types) in unencodable {
            if read_types.iter().any(|t| mutated_types.contains(t)) {
                let rule = &self.spec.rules[rule_idx];
                let message = format!(
                    "Rule '{}' is not a conjunction of `forall v: R => ...` without nested quantifiers, so its preservation by the flows that change its rows was not proven.",
                    rule.name
                );
                self.report("INCONCLUSIVE", &rule.name, None, rule.loc, &message, None);
            }
        }
    }

    fn invariant_finding(
        &self,
        flow: &Flow,
        rule: &InvariantRule,
        check: &RuleCheck,
        m: &Model,
    ) -> PendingFinding {
        let res = &self.spec.resources[check.ridx];
        let (row_name, created, loc) = (check.row_name.as_str(), check.created, check.loc);
        let message = match (check.checkpoint, created) {
            (Checkpoint::LoopIteration, _) => format!(
                "Unbounded inductive check failed: one iteration of the loop in '{}' can take '{}' from a state satisfying the rules into one violating rule '{}'. The body runs once per queried row, so it must preserve the rule on its own: add a guard (`assume` / `if`) inside the loop or fix the mutation.",
                flow.subject, res.name, rule.name
            ),
            (Checkpoint::Commit, true) => format!(
                "Unbounded inductive check failed: '{}' can create a '{}' violating rule '{}'. Fix the initial values or add a guard (`assume` / `if`).",
                flow.subject, res.name, rule.name
            ),
            (Checkpoint::Commit, false) => format!(
                "Unbounded inductive check failed: '{}' can transition '{}' from a valid pre-state into a state violating rule '{}' when a transaction commits. Add a guard (`assume` / `if`) inside the transaction or fix the mutation.",
                flow.subject, res.name, rule.name
            ),
        };
        let pre = if created { "null".to_string() } else { fmt_row_snapshot(m, res, &check.before) };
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
                json_escape_str(row_name),
                pre,
                fmt_row_snapshot(m, res, &check.after)
            ),
        }
    }

    /* ---- Check 10b: Dead `if` branches ---- */

    /// An `if` arm is dead when no valid pre-state satisfying the earlier `assume`s reaches it.
    pub(super) fn verify_dead_branches(&mut self) {
        let rules = self.invariant_rules();
        let mut findings = Vec::new();
        for flow in self.collect_flows() {
            if self.out_of_time() {
                break;
            }
            let mut ex = SymExec::new(self, &rules);
            ex.run(&flow);
            if ex.saw_nonlinear {
                self.nonlinear_seen.set(true);
                continue;
            }
            let mut cut_reported = false;
            for point in std::mem::take(&mut ex.if_points) {
                let mut undecided = false;
                let mut arm_reachable = |cond: BoolExpr| {
                    // Unknown counts as reachable: a branch is only called dead with a proof.
                    match ex.query(point.assumptions_len, &[point.guard.clone(), cond]) {
                        SatResult::Sat(_) => true,
                        SatResult::Unsat => false,
                        SatResult::Unknown => {
                            undecided = true;
                            true
                        }
                    }
                };
                let then_live = arm_reachable(point.cond.clone());
                let else_live = arm_reachable(BoolExpr::not(point.cond.clone()));
                if undecided {
                    findings.push(inconclusive(&flow, point.loc, "dead branch check"));
                } else if ex.assumptions_cut && (then_live || else_live) && !cut_reported {
                    // A live arm might be dead under the rules of rows the run did not bind.
                    cut_reported = true;
                    findings.push(PendingFinding {
                        kind: "INCONCLUSIVE",
                        subject: flow.subject.clone(),
                        branch: flow.branch.clone(),
                        loc: point.loc,
                        message: "The dead branch checks of this flow did not assume the rules of every row the rules reach (too many rows, through references); a branch they find reachable may still be dead.".to_string(),
                        counterexample: "null".to_string(),
                    });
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

    /// Runs the flow twice back to back on the same inputs (an event redelivery runs the
    /// handler for the state the first run left; queries select again); any written cell
    /// (field, state, or the row's existence) that can differ between the state after the
    /// first run and what the second run committed makes the flow non-idempotent. The second
    /// run may stop at a failing `assume`, keeping the transactions it committed before.
    pub(super) fn check_flow_idempotency(&mut self, flow: &Flow) {
        let rules = self.invariant_rules();
        let dispatch = self.event_dispatch(flow);
        let mut ex = SymExec::new(self, &rules);
        ex.model_concurrency = false;
        let mut bodies: Vec<&[Stmt]> = vec![&flow.body];
        if let Some(d) = &dispatch {
            bodies.extend(d.handlers.iter().map(|(_, body)| body.as_slice()));
        }
        // Every event a run may spawn, with what a delivery of it runs.
        let events: Vec<(&str, &[ParamDecl], EventDispatch)> = self
            .spec
            .events
            .iter()
            .filter_map(|ev| Some((ev.name.as_str(), ev.params.as_slice(), self.dispatch_of_event(&ev.name)?)))
            .collect();
        bodies.extend(events.iter().flat_map(|(_, _, d)| d.handlers.iter().map(|(_, body)| body.as_slice())));
        ex.analyse_changed_types(&flow.params, &bodies);
        ex.record_spawns = true;
        ex.run(flow);
        // The first run completes: all of its `assume`s hold.
        let first_run_assumptions = ex.assumptions.len();
        // The events it spawned (and any downstream events they chain-spawn, bounded by event
        // count and total delivery cap so spawn cycles cannot loop) may run before the duplicate
        // arrives (`spawn Reopen(o)` puts the row back into the state the flow handles). Their
        // `assume`s are not hypotheses of the check (only the first run's are): an event whose
        // `assume` fails just does less.
        const MAX_SPAWN_DELIVERIES: usize = 64;
        let mut deliveries = 0usize;
        let mut frontier = std::mem::take(&mut ex.spawned);
        for _depth in 0..events.len() {
            if frontier.is_empty() || deliveries >= MAX_SPAWN_DELIVERIES {
                break;
            }
            for spawn in frontier {
                if deliveries >= MAX_SPAWN_DELIVERIES {
                    break;
                }
                if let Some((_, params, dispatch)) = events.iter().find(|(name, _, _)| *name == spawn.event) {
                    ex.run_spawned(&spawn, params, dispatch);
                    deliveries += 1;
                }
            }
            frontier = std::mem::take(&mut ex.spawned);
        }
        ex.spawned.clear();
        ex.record_spawns = false;
        let after_first: Vec<_> = (0..ex.slot_count()).map(|s| ex.slot_values(s).clone()).collect();
        ex.run_again(flow, dispatch.as_ref());
        // Cells either run wrote (the second run may write rows the first did not touch).
        let mut written: Vec<(usize, Cell, SrcLoc)> = Vec::new();
        for w in &ex.cell_writes {
            match written.iter_mut().find(|(s, c, _)| *s == w.slot && *c == w.cell) {
                Some(entry) => entry.2 = w.loc,
                None => written.push((w.slot, w.cell, w.loc)),
            }
        }
        if ex.saw_nonlinear {
            self.nonlinear_seen.set(true);
            return;
        }

        let mut findings = Vec::new();
        for (slot, cell, loc) in written {
            // A duplicate `create` is reported separately (NON_IDEMPOTENT_MUTATION on the create).
            // One finding per statement: its rows may be the same row under two names.
            if ex.slot_created(slot) || findings.iter().any(|f: &PendingFinding| f.loc == loc) {
                continue;
            }
            let once_values = after_first.get(slot).cloned().unwrap_or_else(|| ex.slot_values_before_run(slot));
            let (Some(once), Some(twice)) = (once_values.get(cell), ex.committed_values(slot).get(cell)) else {
                continue;
            };
            let initial = ex.slot_pre_values(slot).get(cell);
            let differs = BoolExpr::not(val_equal(&once, &twice));
            let shown: Vec<&Val> = [&once, &twice].into_iter().chain(initial.as_ref()).collect();
            let m = match ex.query_finding(first_run_assumptions, &[differs], &shown) {
                (SatResult::Sat(m), _) => m,
                (SatResult::Unsat, _) => continue,
                (SatResult::Unknown, rules_cut) => {
                    let report = if rules_cut { inconclusive_rows_cut } else { inconclusive };
                    findings.push(report(flow, loc, "idempotency check"));
                    continue;
                }
            };

            let res = &self.spec.resources[ex.slot_type(slot)];
            let cell_name = match cell {
                Cell::State => "state",
                Cell::Field(f) => res.fields[f].name.as_str(),
                Cell::Alive => "exists",
            };
            let show = |val: &Val| match (cell, val) {
                (Cell::State, Val::Int(st)) => json_escape_str(&state_name(&m, res, st)),
                _ => fmt_value(&m, val),
            };
            let initial = initial.map(|v| show(&v)).unwrap_or_default();
            let target = format!("{}.{}", ex.slot_name(slot), cell_name);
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

    /// For an event handler flow, what a redelivery dispatches on: every handler of the event,
    /// keyed by each state it receives.
    fn event_dispatch(&self, flow: &Flow) -> Option<EventDispatch> {
        flow.entry_state.as_ref()?;
        self.dispatch_of_event(&flow.subject)
    }

    /// What a delivery of event `name` runs, per state of its primary row.
    fn dispatch_of_event(&self, name: &str) -> Option<EventDispatch> {
        let eidx = self.spec.events.iter().position(|e| e.name == name)?;
        let ev = &self.spec.events[eidx];
        let (primary, ridx) = Self::event_primary_param(ev)?;
        let mut handlers = Vec::new();
        for state in 0..self.spec.resources[ridx].states.len() {
            if let Some(hidx) = ev.handlers.iter().position(|h| self.handler_receives(ev, ridx, h, state)) {
                handlers.push((state, self.summary.handler(eidx, hidx).stmts().to_vec()));
            }
        }
        Some(EventDispatch { primary, handlers })
    }

    /// The states of its primary row in which an event handler runs: its own state, plus the
    /// child states a lower layer maps to it (`map Retrying -> Pending`) that have no handler of
    /// their own.
    pub(super) fn handler_entry_states(&self, event_name: &str, handled: usize) -> Vec<usize> {
        let Some(ev) = self.spec.events.iter().find(|e| e.name == event_name) else { return vec![handled] };
        let Some((_, ridx)) = Self::event_primary_param(ev) else { return vec![handled] };
        let Some(h) = ev.handlers.iter().find(|h| h.state_idx == Some(handled)) else { return vec![handled] };
        (0..self.spec.resources[ridx].states.len()).filter(|&s| self.handler_receives(ev, ridx, h, s)).collect()
    }

    fn handler_receives(&self, ev: &EventDecl, ridx: usize, h: &EventHandler, state: usize) -> bool {
        let Some(handled) = h.state_idx else { return false };
        if handled == state {
            return true;
        }
        let res = &self.spec.resources[ridx];
        let has_own_handler = ev.handlers.iter().any(|o| o.state_idx == Some(state));
        !has_own_handler
            && self.state_maps_to(res, state, handled)
            && self.is_strict_descendant_layer(res.state_layer[state], ev.layer_idx)
    }

    /* ---- Check 6c: Liveness transition graph ---- */

    /// `must[ridx]` holds every `(from, to)` transition proven feasible (`Sat`), and `may[ridx]`
    /// additionally holds undecided (`Unknown`) transitions, honouring `assume`/`if` guards and
    /// event handler states (only for resources with liveness rules). Forward BFS uses `must`
    /// and reverse BFS uses `may`, so an undecided transition can neither fabricate a reachable
    /// trap state nor hide a possible exit from one.
    pub(super) fn liveness_transition_edges(&mut self) -> LivenessEdges {
        let mut edges = LivenessEdges {
            must: vec![Vec::new(); self.spec.resources.len()],
            may: vec![Vec::new(); self.spec.resources.len()],
        };
        let watched: Vec<usize> = self.spec.liveness.iter().filter_map(|l| l.res_idx).collect();
        if watched.is_empty() {
            return edges;
        }
        let rules = self.invariant_rules();
        for flow in self.collect_flows() {
            if self.out_of_time() {
                break;
            }
            let mut ex = SymExec::new(self, &rules);
            ex.run(&flow);
            // Unknown products only add transitions (never a spurious trap), but say so.
            if ex.saw_nonlinear {
                self.nonlinear_seen.set(true);
            }
            for w in std::mem::take(&mut ex.state_writes) {
                let ridx = w.ridx;
                if !watched.contains(&ridx) {
                    continue;
                }
                let committed = w.assumptions_len.unwrap_or(ex.assumptions.len());
                let n_states = self.spec.resources[ridx].states.len();
                for from in 0..n_states {
                    for to in 0..n_states {
                        let fixed_target = w.after.terms.is_empty() && w.after.constant != to as i64;
                        if from == to || fixed_target || edges.must[ridx].contains(&(from, to)) {
                            continue;
                        }
                        let goals = [
                            w.guard.clone(),
                            BoolExpr::eq_lin(&w.before, &LinExpr::constant(from as i64)),
                            BoolExpr::eq_lin(&w.after, &LinExpr::constant(to as i64)),
                        ];
                        match ex.query(committed, &goals) {
                            SatResult::Sat(_) => {
                                edges.must[ridx].push((from, to));
                                if !edges.may[ridx].contains(&(from, to)) {
                                    edges.may[ridx].push((from, to));
                                }
                                // The edge may need a row whose rules the run did not assume.
                                if ex.assumptions_cut {
                                    self.liveness_undecided.set(true);
                                }
                            }
                            SatResult::Unsat => {}
                            // An undecided edge may or may not exist: include it in `may` only
                            // (neither assuming it reaches a trap nor ruling out an exit) and
                            // flag the run so liveness results are not reported as proven.
                            SatResult::Unknown => {
                                if !edges.may[ridx].contains(&(from, to)) {
                                    edges.may[ridx].push((from, to));
                                }
                                self.liveness_undecided.set(true);
                            }
                        }
                    }
                }
            }
        }
        edges
    }
}

/// The top-level conjuncts of a rule body, without literal `true`s.
fn rule_conjuncts(body: &Expr) -> Vec<&Expr> {
    match &body.kind {
        ExprKind::Binary { op: BinaryOp::And, lhs, rhs } => {
            let mut out = rule_conjuncts(lhs);
            out.extend(rule_conjuncts(rhs));
            out
        }
        ExprKind::BoolLit(true) => Vec::new(),
        _ => vec![body],
    }
}

/// `forall v: R => body` with no quantifier inside `body`, as `(v, R, body)`.
fn checkable_forall(e: &Expr) -> Option<(&str, usize, &Expr)> {
    match &e.kind {
        ExprKind::Quant { is_forall: true, var_name, res_idx: Some(ridx), body, .. } if !contains_quantifier(body) => {
            Some((var_name.as_str(), *ridx, body))
        }
        _ => None,
    }
}

fn contains_quantifier(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Quant { .. } => true,
        ExprKind::Field { target, .. } => contains_quantifier(target),
        ExprKind::RelCall { arg0, arg1, .. } => contains_quantifier(arg0) || contains_quantifier(arg1),
        ExprKind::InGroup { actor, .. } => contains_quantifier(actor),
        ExprKind::Unary { operand, .. } => contains_quantifier(operand),
        ExprKind::Binary { lhs, rhs, .. } => contains_quantifier(lhs) || contains_quantifier(rhs),
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => false,
    }
}

/// Every field access in `e` is `var.field` (no reference is followed to another row).
fn reads_only_own_fields(e: &Expr, var: &str) -> bool {
    match &e.kind {
        ExprKind::Field { target, .. } => matches!(&target.kind, ExprKind::Ident { name, .. } if name == var),
        ExprKind::RelCall { arg0, arg1, .. } => reads_only_own_fields(arg0, var) && reads_only_own_fields(arg1, var),
        ExprKind::InGroup { actor, .. } => reads_only_own_fields(actor, var),
        ExprKind::Unary { operand, .. } => reads_only_own_fields(operand, var),
        ExprKind::Binary { lhs, rhs, .. } => reads_only_own_fields(lhs, var) && reads_only_own_fields(rhs, var),
        ExprKind::Quant { .. } => false,
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => true,
    }
}

/// The flows' indices, every action's flows before the flows calling it (depth first, in
/// declaration order otherwise; in a call cycle the action reached first goes last).
fn callees_first(flows: &[Flow]) -> Vec<usize> {
    fn collect_calls<'a>(stmts: &'a [Stmt], out: &mut Vec<&'a str>) {
        for st in stmts {
            match &st.kind {
                StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => out.push(callee),
                StmtKind::If { then_body, else_body, .. } => {
                    collect_calls(then_body, out);
                    collect_calls(else_body, out);
                }
                StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => collect_calls(body, out),
                _ => {}
            }
        }
    }
    fn visit<'a>(subject: &'a str, flows: &'a [Flow], visited: &mut Vec<&'a str>, order: &mut Vec<usize>) {
        if visited.contains(&subject) {
            return;
        }
        visited.push(subject);
        let own: Vec<usize> = (0..flows.len()).filter(|&i| flows[i].subject == subject).collect();
        for &i in &own {
            let mut calls = Vec::new();
            collect_calls(&flows[i].body, &mut calls);
            for callee in calls {
                visit(callee, flows, visited, order);
            }
        }
        order.extend(own);
    }
    let mut visited = Vec::new();
    let mut order = Vec::with_capacity(flows.len());
    for flow in flows {
        visit(&flow.subject, flows, &mut visited, &mut order);
    }
    order
}
