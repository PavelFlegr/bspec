//! Check 6: Multi-step concurrent interleavings (`TOCTOU_INTERLEAVING_BUG`) and TLA+-style
//! liveness reachability (`LIVENESS_VIOLATION`).

use super::{json_escape_str, walk_stmts, Verifier};
use crate::ast::*;

#[derive(Clone, Copy)]
enum StateMutation {
    SetLiteral(usize),
    SetDynamic,
    Delete,
    Upsert,
}

/// Program-order state for the TOCTOU scan: every row whose state the flow has checked, with
/// the first remote call made since its latest check (`None` while the check is fresh).
#[derive(Clone, Default, PartialEq)]
struct StateChecks {
    rows: std::collections::BTreeMap<String, Option<String>>,
}

impl StateChecks {
    /// Dominating state check: refreshes `var` (clearing any earlier stale mark).
    fn recheck(&mut self, var: &str) {
        self.rows.insert(var.to_string(), None);
    }

    /// Non-dominating state inspection (e.g. inside `or`): starts tracking `var` if new,
    /// without clearing an existing stale mark after a yield.
    fn note_inspected(&mut self, var: &str) {
        self.rows.entry(var.to_string()).or_insert(None);
    }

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

    fn merge(&mut self, other: &StateChecks) {
        for (var, stale) in &other.rows {
            let mine = self.rows.entry(var.clone()).or_insert_with(|| stale.clone());
            if mine.is_none() {
                *mine = stale.clone();
            }
        }
    }
}

#[derive(Default)]
struct StaleCheckScan {
    out: Vec<StaleWrite>,
    loop_entries: std::collections::HashMap<(usize, usize, usize), StateChecks>,
    /// When `true` (used while checking whether a callee guards its own parameter writes),
    /// only state checks executed inside a `tx` clear a stale mark.
    require_in_tx_recheck: bool,
}

struct StaleWrite {
    var: String,
    yield_call: String,
    via_call: Option<String>,
    loc: SrcLoc,
}

fn loc_key(loc: SrcLoc) -> (usize, usize, usize) {
    (loc.file, loc.line, loc.col)
}

impl<'a> Verifier<'a> {
    pub(super) fn verify_interleavings_and_liveness(&mut self) {
        struct Flow {
            label: String,
            params: Vec<ParamDecl>,
            body: Vec<Stmt>,
            dispatch_var: Option<String>,
        }
        let mut res_mutators: Vec<(usize, String, String)> = Vec::new();
        let mut flows: Vec<Flow> = Vec::new();
        for (aidx, act) in self.spec.actions.iter().enumerate() {
            for (br, stmts) in act.branches.iter().zip(self.summary.branch_stmts(aidx)) {
                if stmts.is_empty() {
                    continue;
                }
                flows.push(Flow {
                    label: format!("{} :: {}", act.name, Self::branch_label(br)),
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
            for (ridx, mutation) in effects {
                let effect = match mutation {
                    StateMutation::SetLiteral(st) => format!("sets state = {}", self.spec.resources[ridx].states[st]),
                    StateMutation::SetDynamic => "modifies state".to_string(),
                    StateMutation::Delete => "deletes resource".to_string(),
                    StateMutation::Upsert => "upserts resource".to_string(),
                };
                res_mutators.push((ridx, label.clone(), effect));
            }
        }
        let transition_edges = self.liveness_transition_edges();

        // 6b. Multi-step TOCTOU Interleaving check.
        for Flow { label, params, body, dispatch_var } in &flows {
            if self.out_of_time() {
                return;
            }
            let (subject, branch) = label.split_once(" :: ").unwrap_or((label.as_str(), ""));
            let row_vars = self.row_var_bindings(params, body);
            let mut checks = StateChecks::default();
            if let Some(var) = dispatch_var {
                checks.recheck(var);
            }
            let mut scan = StaleCheckScan::default();
            self.scan_stale_state_checks(body, false, &mut checks, &mut scan, &mut Vec::new());
            let mut seen = std::collections::HashSet::new();
            let stale: Vec<StaleWrite> = scan
                .out
                .into_iter()
                .filter(|w| seen.insert((w.var.clone(), loc_key(w.loc))))
                .collect();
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

        // 6c. TLA+-style Liveness Model Checker (`liveness L { Res: From ~> T1 | T2 }`).
        // Forward reachability from `from_idx` uses `must` edges (`Sat` only), whereas reverse
        // reachability to `target_state_idxs` uses `may` edges (`Sat | Unknown`), so an
        // undecided transition cannot fabricate a reachable trap state.
        let liveness_rules = self.spec.liveness.clone();
        for lv in liveness_rules {
            let (Some(ridx), Some(from_idx)) = (lv.res_idx, lv.from_state_idx) else {
                continue;
            };
            if lv.target_state_idxs.is_empty() {
                continue;
            }
            let n_states = self.spec.resources[ridx].states.len();
            let must_edges = &transition_edges.must[ridx];
            let may_edges = &transition_edges.may[ridx];

            let mut can_reach = vec![false; n_states];
            let mut q = std::collections::VecDeque::new();
            for &t in &lv.target_state_idxs {
                can_reach[t] = true;
                q.push_back(t);
            }
            while let Some(cur) = q.pop_front() {
                for &(u, v) in may_edges {
                    if v == cur && !can_reach[u] {
                        can_reach[u] = true;
                        q.push_back(u);
                    }
                }
            }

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
                for &(a, b) in must_edges {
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

    /// Variables whose `.state` is constrained on *every* truth assignment making `e` equal to
    /// `polarity` (conjunctive under `polarity == true`, De Morgan dual under `false`). An `or`
    /// such as `o.state == Pending or bypass` does NOT dominate the guarded block unless both
    /// disjuncts check `o.state`.
    fn dominating_state_vars(e: &Expr, polarity: bool) -> Vec<String> {
        match &e.kind {
            ExprKind::Unary { op: UnaryOp::Not, operand } => Self::dominating_state_vars(operand, !polarity),
            ExprKind::Binary { op: BinaryOp::And, lhs, rhs } => {
                let l = Self::dominating_state_vars(lhs, polarity);
                let r = Self::dominating_state_vars(rhs, polarity);
                if polarity { union_names(l, r) } else { intersect_names(l, r) }
            }
            ExprKind::Binary { op: BinaryOp::Or, lhs, rhs } => {
                let l = Self::dominating_state_vars(lhs, polarity);
                let r = Self::dominating_state_vars(rhs, polarity);
                if polarity { intersect_names(l, r) } else { union_names(l, r) }
            }
            ExprKind::Binary { op: BinaryOp::Implies, lhs, rhs } => {
                let l = Self::dominating_state_vars(lhs, !polarity);
                let r = Self::dominating_state_vars(rhs, polarity);
                if polarity { intersect_names(l, r) } else { union_names(l, r) }
            }
            _ => {
                let mut out = Vec::new();
                Self::any_state_vars(e, &mut out);
                out
            }
        }
    }

    /// Every variable whose `.state` is read anywhere in `e` (starts tracking before a yield).
    fn any_state_vars(e: &Expr, out: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Field { target, field, .. } if field == "state" => {
                if let ExprKind::Ident { name, .. } = &target.kind {
                    if !out.contains(name) {
                        out.push(name.clone());
                    }
                }
            }
            ExprKind::Unary { operand, .. } => Self::any_state_vars(operand, out),
            ExprKind::Binary { lhs, rhs, .. } => {
                Self::any_state_vars(lhs, out);
                Self::any_state_vars(rhs, out);
            }
            ExprKind::RelCall { arg0, arg1, .. } => {
                Self::any_state_vars(arg0, out);
                Self::any_state_vars(arg1, out);
            }
            ExprKind::InGroup { actor, .. } => Self::any_state_vars(actor, out),
            _ => {}
        }
    }

    fn apply_cond_state_checks(cond: &Expr, polarity: bool, in_tx: bool, require_in_tx: bool, checks: &mut StateChecks) {
        let mut any = Vec::new();
        Self::any_state_vars(cond, &mut any);
        for v in &any {
            checks.note_inspected(v);
        }
        if !require_in_tx || in_tx {
            for v in Self::dominating_state_vars(cond, polarity) {
                checks.recheck(&v);
            }
        }
    }

    fn collect_state_effects(&self, params: &[ParamDecl], stmts: &[Stmt], out: &mut Vec<(usize, StateMutation)>) {
        let row_vars = self.row_var_bindings(params, stmts);
        let row_res = |name: &str| row_vars.iter().rev().find(|(v, _)| v == name).map(|&(_, ridx)| ridx);
        walk_stmts(stmts, &mut |st| match &st.kind {
            StmtKind::Assign { target_name, field_name, value } if field_name == "state" => {
                if let Some(ridx) = row_res(target_name) {
                    let mutation = match &value.kind {
                        ExprKind::Ident { state_val_idx: Some(to_st), .. } => StateMutation::SetLiteral(*to_st),
                        _ => StateMutation::SetDynamic,
                    };
                    out.push((ridx, mutation));
                }
            }
            StmtKind::Upsert { res_name, .. } => {
                if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                    if !self.spec.resources[ridx].states.is_empty() {
                        out.push((ridx, StateMutation::Upsert));
                    }
                }
            }
            StmtKind::Delete { target_name, by_key: None } => {
                if let Some(ridx) = row_res(target_name) {
                    out.push((ridx, StateMutation::Delete));
                }
            }
            StmtKind::Delete { target_name, by_key: Some(_) } => {
                if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *target_name) {
                    out.push((ridx, StateMutation::Delete));
                }
            }
            _ => {}
        });
    }

    fn scan_stale_state_checks(
        &self,
        stmts: &[Stmt],
        in_tx: bool,
        checks: &mut StateChecks,
        scan: &mut StaleCheckScan,
        callee_guard_stack: &mut Vec<(usize, usize, bool)>,
    ) -> bool {
        for st in stmts {
            match &st.kind {
                StmtKind::Return { .. } => return false,
                StmtKind::Assume { cond } => {
                    Self::apply_cond_state_checks(cond, true, in_tx, scan.require_in_tx_recheck, checks);
                }
                StmtKind::If { cond, then_body, else_body } => {
                    let mut after: Option<StateChecks> = None;
                    for (arm, polarity) in [(then_body, true), (else_body, false)] {
                        let mut arm_checks = checks.clone();
                        Self::apply_cond_state_checks(cond, polarity, in_tx, scan.require_in_tx_recheck, &mut arm_checks);
                        if self.scan_stale_state_checks(arm, in_tx, &mut arm_checks, scan, callee_guard_stack) {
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
                            if !self.param_cells_written(callee, param_idx).is_empty()
                                && self.callee_has_unguarded_param_write(callee, param_idx, in_tx, callee_guard_stack)
                            {
                                scan.out.push(StaleWrite {
                                    var: name.clone(),
                                    yield_call,
                                    via_call: Some(callee.clone()),
                                    loc: st.loc,
                                });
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
                    if filter_cols.iter().any(|c| c == "state") && (!scan.require_in_tx_recheck || in_tx) {
                        checks.recheck(var);
                    }
                }
                StmtKind::Create { var_name: Some(var), .. } | StmtKind::Upsert { var_name: Some(var), .. } => {
                    checks.forget(var);
                }
                StmtKind::Tx { body, .. } => {
                    if !self.scan_stale_state_checks(body, true, checks, scan, callee_guard_stack) {
                        return false;
                    }
                }
                StmtKind::ForQuery { var_name, filter_cols, body, .. } => {
                    let filters_state = filter_cols.iter().any(|c| c == "state");
                    *checks = self.scan_loop_stale_checks(
                        st.loc,
                        var_name,
                        filters_state,
                        body,
                        in_tx,
                        checks,
                        scan,
                        callee_guard_stack,
                    );
                }
                _ => {}
            }
        }
        true
    }

    /// Whether calling `callee` (inside a caller `tx` when `caller_in_tx` is true) can reach a
    /// write to parameter `param_idx` that is NOT dominated by an in-`tx` state check on that
    /// parameter.
    fn callee_has_unguarded_param_write(
        &self,
        callee: &str,
        param_idx: usize,
        caller_in_tx: bool,
        stack: &mut Vec<(usize, usize, bool)>,
    ) -> bool {
        let Some(cidx) = self.spec.actions.iter().position(|a| a.name == callee) else { return true };
        let Some(param) = self.spec.actions[cidx].params.get(param_idx) else { return false };
        let key = (cidx, param_idx, caller_in_tx);
        if stack.contains(&key) {
            return false;
        }
        stack.push(key);
        let param_name = param._name.clone();
        let mut has_unguarded = false;
        for stmts in self.summary.branch_stmts(cidx) {
            if stmts.is_empty() {
                continue;
            }
            let mut checks = StateChecks::default();
            checks.rows.insert(param_name.clone(), Some("<caller>".to_string()));
            let mut inner_scan = StaleCheckScan { require_in_tx_recheck: true, ..Default::default() };
            self.scan_stale_state_checks(stmts, caller_in_tx, &mut checks, &mut inner_scan, stack);
            if inner_scan.out.iter().any(|w| w.var == param_name) {
                has_unguarded = true;
                break;
            }
        }
        stack.pop();
        has_unguarded
    }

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
        callee_guard_stack: &mut Vec<(usize, usize, bool)>,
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
            if filters_state && (!scan.require_in_tx_recheck || in_tx) {
                iteration.recheck(var_name);
            }
            let completed = self.scan_stale_state_checks(body, in_tx, &mut iteration, scan, callee_guard_stack);
            iteration.forget(var_name);
            let mut next = entry.clone();
            if completed {
                next.merge(&iteration);
            }
            if next == entry {
                scan.loop_entries.insert(key, entry.clone());
                return entry;
            }
            entry = next;
        }
    }
}

fn union_names(mut a: Vec<String>, b: Vec<String>) -> Vec<String> {
    for name in b {
        if !a.contains(&name) {
            a.push(name);
        }
    }
    a
}

fn intersect_names(a: Vec<String>, b: Vec<String>) -> Vec<String> {
    a.into_iter().filter(|name| b.contains(name)).collect()
}
