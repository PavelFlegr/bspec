//! Check 10 coordinator plus Saga partial-failure compensation (`UNCOMPENSATED_PARTIAL_FAILURE`)
//! and PII / sensitive data egress (`PII_EGRESS`).

use super::{block_always_returns, json_escape_str, push_unique, summary, walk_stmts, Verifier};
use crate::ast::*;

#[derive(Default)]
struct SuccessWrites {
    /// `(res_idx, Option<param_idx>)` for every row or resource type mutated/created/deleted
    /// along the success path (`Some(p)` when written through action parameter `p`, `None` when
    /// selected by value, created, upserted, or deleted by key).
    targets: Vec<(usize, Option<usize>)>,
}

/// Outcome of scanning a block for a strict cross-system call after a committed `tx` write.
struct SagaScan {
    found_call: Option<String>,
    /// Whether some execution path through the block falls through to the statement after it.
    falls_through: bool,
    /// Whether some `return` inside the block exited after a `tx` write had already committed
    /// (needed when header `calls` run upon `return`).
    returned_after_write: bool,
}

impl<'a> Verifier<'a> {
    pub(super) fn verify_advanced_checks(&mut self) {
        // 10a. Saga / Partial-Failure Compensation (`UNCOMPENSATED_PARTIAL_FAILURE`).
        for aidx in 0..self.spec.actions.len() {
            if self.out_of_time() {
                return;
            }
            let act = &self.spec.actions[aidx];
            let owner_sys = act.system_idx;
            let summary = std::rc::Rc::clone(&self.summary);
            let branch_stmts: Vec<&[Stmt]> = summary.branch_stmts(aidx).collect();
            for (bidx, ok_br) in act.branches.iter().enumerate().filter(|(_, b)| b.category == ErrorCategory::Ok) {
                let ok_effects = summary.branch(aidx, bidx);
                let ok_stmts = ok_effects.stmts();
                let Some(remote_callee) = self.find_cross_call_after_tx_write(ok_effects, owner_sys) else {
                    continue;
                };
                let written = self.success_path_writes(&act.params, ok_stmts);
                let mut has_compensation = act.branches.iter().zip(&branch_stmts).any(|(b, stmts)| {
                    matches!(b.category, ErrorCategory::Timeout | ErrorCategory::Fault(_))
                        && !b.spawns.is_empty()
                        && self.compensates(&act.params, stmts, &written)
                });
                if !has_compensation {
                    walk_stmts(ok_stmts, &mut |st| {
                        if has_compensation {
                            return;
                        }
                        if let StmtKind::Call { handlers, .. } | StmtKind::LetCall { handlers, .. } = &st.kind {
                            if handlers.iter().any(|h| {
                                matches!(h.category, ErrorCategory::Timeout | ErrorCategory::Fault(_))
                                    && self.compensates(&act.params, &h.body, &written)
                            }) {
                                has_compensation = true;
                            }
                        }
                    });
                }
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

        // 10b. SMT Dead-Branch Detection (`DEAD_BRANCH`).
        self.verify_dead_branches();

        // 10c. Confused-Deputy / Privilege Escalation (`CONFUSED_DEPUTY`).
        self.verify_confused_deputy();

        // 10d. PII / Sensitive Data Egress (`PII_EGRESS`).
        for aidx in 0..self.spec.actions.len() {
            if self.out_of_time() {
                return;
            }
            let act_name = self.spec.actions[aidx].name.clone();
            let params = self.spec.actions[aidx].params.clone();
            let branches = self.spec.actions[aidx].branches.clone();
            for br in &branches {
                let bl = Self::branch_label(br);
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

    fn find_cross_call_after_tx_write(&self, branch: &summary::BranchEffects, owner_sys: Option<usize>) -> Option<String> {
        let mut seen_tx_write = false;
        let body_scan = self.find_cross_call_after(branch.body(), owner_sys, &mut seen_tx_write);
        if body_scan.found_call.is_some() {
            return body_scan.found_call;
        }
        // Header `calls` execute whenever the branch completes (either by falling through or via
        // an early `return`), after all transactions on that path have committed.
        if (body_scan.falls_through && seen_tx_write) || body_scan.returned_after_write {
            let mut header_seen = true;
            return self.find_cross_call_after(branch.header_effects(), owner_sys, &mut header_seen).found_call;
        }
        None
    }

    /// Program-order scan for the first strict cross-system call made after a committed `tx`
    /// write. A branch ending in `return` does NOT leak `seen_tx_write = true` to statements
    /// after an enclosing `if`.
    fn find_cross_call_after(&self, stmts: &[Stmt], owner_sys: Option<usize>, seen_tx_write: &mut bool) -> SagaScan {
        let mut returned_after_write = false;
        for st in stmts {
            match &st.kind {
                StmtKind::Return { .. } => {
                    returned_after_write |= *seen_tx_write;
                    return SagaScan { found_call: None, falls_through: false, returned_after_write };
                }
                StmtKind::Tx { body, .. } => {
                    let writes = self.summary.tx_writes(self.spec, body);
                    if block_always_returns(body) {
                        returned_after_write |= *seen_tx_write || writes;
                        return SagaScan { found_call: None, falls_through: false, returned_after_write };
                    }
                    let mut inner_seen = *seen_tx_write || writes;
                    let inner = self.find_cross_call_after_returns_only(body, &mut inner_seen);
                    returned_after_write |= inner;
                    if writes {
                        *seen_tx_write = true;
                    }
                }
                StmtKind::Call { callee, best_effort, .. } | StmtKind::LetCall { callee, best_effort, .. } => {
                    if *seen_tx_write && !*best_effort {
                        if let Some(path) = self.reaches_cross_system_call(callee, owner_sys, true, &mut Vec::new()) {
                            return SagaScan { found_call: Some(path), falls_through: true, returned_after_write };
                        }
                    }
                    if self.summary.action_named(self.spec, callee).is_some_and(|c| c.commits_writes()) {
                        *seen_tx_write = true;
                    }
                }
                StmtKind::If { then_body, else_body, .. } => {
                    let (mut then_seen, mut else_seen) = (*seen_tx_write, *seen_tx_write);
                    let then_scan = self.find_cross_call_after(then_body, owner_sys, &mut then_seen);
                    if then_scan.found_call.is_some() {
                        return then_scan;
                    }
                    let else_scan = self.find_cross_call_after(else_body, owner_sys, &mut else_seen);
                    if else_scan.found_call.is_some() {
                        return else_scan;
                    }
                    returned_after_write |= then_scan.returned_after_write || else_scan.returned_after_write;
                    match (then_scan.falls_through, else_scan.falls_through) {
                        (false, false) => {
                            return SagaScan { found_call: None, falls_through: false, returned_after_write };
                        }
                        (true, false) => *seen_tx_write = then_seen,
                        (false, true) => *seen_tx_write = else_seen,
                        (true, true) => *seen_tx_write = then_seen || else_seen,
                    }
                }
                StmtKind::ForQuery { body, .. } => {
                    let committed_before = *seen_tx_write;
                    let mut iter_seen = *seen_tx_write;
                    let first = self.find_cross_call_after(body, owner_sys, &mut iter_seen);
                    if first.found_call.is_some() {
                        return first;
                    }
                    returned_after_write |= first.returned_after_write;
                    if first.falls_through {
                        *seen_tx_write |= iter_seen;
                        if !committed_before && *seen_tx_write {
                            let mut second_seen = *seen_tx_write;
                            let second = self.find_cross_call_after(body, owner_sys, &mut second_seen);
                            if second.found_call.is_some() {
                                return second;
                            }
                            returned_after_write |= second.returned_after_write;
                        }
                    }
                }
                _ => {}
            }
        }
        SagaScan { found_call: None, falls_through: true, returned_after_write }
    }

    /// Checks whether any `return` nested inside a `tx` body can be reached on a path that wrote.
    fn find_cross_call_after_returns_only(&self, stmts: &[Stmt], seen_write: &mut bool) -> bool {
        let mut any_ret = false;
        walk_stmts(stmts, &mut |st| {
            if matches!(st.kind, StmtKind::Return { .. }) {
                any_ret |= *seen_write;
            }
        });
        any_ret
    }

    /// Whether calling `callee` from a flow owned by `owner_sys` (`None` for an unowned local
    /// flow) reaches an action owned by another system (`target.system_idx.is_some() &&
    /// owner_sys != target.system_idx`).
    pub(super) fn reaches_cross_system_call(
        &self,
        callee: &str,
        owner_sys: Option<usize>,
        strict_only: bool,
        visited: &mut Vec<String>,
    ) -> Option<String> {
        let tidx = self.spec.actions.iter().position(|a| a.name == callee)?;
        let target = &self.spec.actions[tidx];
        if (strict_only && target.best_effort) || visited.iter().any(|v| v == callee) {
            return None;
        }
        if target.system_idx.is_some() && owner_sys != target.system_idx {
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
                        found = self
                            .reaches_cross_system_call(inner, owner_sys, strict_only, visited)
                            .map(|path| format!("{} -> {}", callee, path));
                    }
                }
            });
        }
        found
    }

    /// Walks statements along the success path without descending into per-call failure handlers.
    fn walk_success_stmts<'s>(stmts: &'s [Stmt], visit: &mut impl FnMut(&'s Stmt)) {
        for st in stmts {
            visit(st);
            match &st.kind {
                StmtKind::If { then_body, else_body, .. } => {
                    Self::walk_success_stmts(then_body, visit);
                    Self::walk_success_stmts(else_body, visit);
                }
                StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => {
                    Self::walk_success_stmts(body, visit);
                }
                _ => {}
            }
        }
    }

    /// Resource targets `(res_idx, Option<param_idx>)` written, created, upserted, or deleted
    /// (directly or via `callee` summaries) along the success path.
    fn success_path_writes(&self, params: &[ParamDecl], stmts: &[Stmt]) -> SuccessWrites {
        let mut written = SuccessWrites::default();
        let rows = self.row_var_bindings(params, stmts);
        let resource_named = |name: &str| self.spec.resources.iter().position(|r| r.name == name);
        let target_of_var = |name: &str| {
            let ridx = Self::row_var_res(&rows, name)?;
            let param_idx = params.iter().position(|p| p.name == name);
            Some((ridx, param_idx))
        };
        Self::walk_success_stmts(stmts, &mut |st| match &st.kind {
            StmtKind::Assign { target_name, .. } | StmtKind::Delete { target_name, by_key: None } => {
                if let Some(target) = target_of_var(target_name) {
                    push_unique(&mut written.targets, target);
                }
            }
            StmtKind::Delete { target_name, by_key: Some(_) } => {
                if let Some(t) = resource_named(target_name) {
                    push_unique(&mut written.targets, (t, None));
                }
            }
            StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                if let Some(cidx) = self.spec.actions.iter().position(|a| a.name == *callee) {
                    let c = &self.summary.actions[cidx];
                    let callee_params = &self.spec.actions[cidx].params;
                    for &(row, _) in &c.writes {
                        let mapped = match row {
                            summary::RowRef::Param(i) => args
                                .get(i)
                                .and_then(|arg| match &arg.kind {
                                    ExprKind::Ident { name, .. } => target_of_var(name),
                                    _ => None,
                                })
                                .or_else(|| summary::row_type(self.spec, callee_params, row).map(|t| (t, None))),
                            _ => summary::row_type(self.spec, callee_params, row).map(|t| (t, None)),
                        };
                        if let Some(target) = mapped {
                            push_unique(&mut written.targets, target);
                        }
                    }
                    for &t in &c.creates {
                        push_unique(&mut written.targets, (t, None));
                    }
                }
            }
            StmtKind::Create { res_name, .. } | StmtKind::Upsert { res_name, .. } => {
                if let Some(t) = resource_named(res_name) {
                    push_unique(&mut written.targets, (t, None));
                }
            }
            _ => {}
        });
        written
    }

    fn compensates(&self, params: &[ParamDecl], branch: &[Stmt], written: &SuccessWrites) -> bool {
        let rows = self.row_var_bindings(params, branch);
        let resource_named = |name: &str| self.spec.resources.iter().position(|r| r.name == name);
        let target_of_var = |name: &str| {
            let ridx = Self::row_var_res(&rows, name)?;
            let param_idx = params.iter().position(|p| p.name == name);
            Some((ridx, param_idx))
        };
        let matches_written = |(ridx, param): (usize, Option<usize>)| {
            written.targets.iter().any(|&(wr, wp)| {
                wr == ridx
                    && match (wp, param) {
                        (Some(a), Some(b)) => a == b,
                        _ => true,
                    }
            })
        };
        let names_written_row = |args: &[Expr]| {
            args.iter().any(|a| {
                rows.iter().any(|(v, ridx)| {
                    Self::expr_mentions_ident(a, v)
                        && matches_written((*ridx, params.iter().position(|p| p.name == *v)))
                })
            })
        };
        let mut found = false;
        walk_stmts(branch, &mut |st| {
            found |= match &st.kind {
                StmtKind::Assign { target_name, .. } | StmtKind::Delete { target_name, by_key: None } => {
                    target_of_var(target_name).is_some_and(matches_written)
                }
                StmtKind::Delete { target_name, by_key: Some(_) } => {
                    resource_named(target_name).is_some_and(|t| matches_written((t, None)))
                }
                StmtKind::Create { res_name, .. } | StmtKind::Upsert { res_name, .. } => {
                    resource_named(res_name).is_some_and(|t| matches_written((t, None)))
                }
                StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                    names_written_row(args)
                        || self.spec.actions.iter().position(|a| a.name == *callee).is_some_and(|cidx| {
                            let c = &self.summary.actions[cidx];
                            let callee_params = &self.spec.actions[cidx].params;
                            c.writes.iter().any(|&(row, _)| {
                                let mapped = match row {
                                    summary::RowRef::Param(i) => args
                                        .get(i)
                                        .and_then(|arg| match &arg.kind {
                                            ExprKind::Ident { name, .. } => target_of_var(name),
                                            _ => None,
                                        })
                                        .or_else(|| summary::row_type(self.spec, callee_params, row).map(|t| (t, None))),
                                    _ => summary::row_type(self.spec, callee_params, row).map(|t| (t, None)),
                                };
                                mapped.is_some_and(matches_written)
                            }) || c.creates.iter().any(|&t| matches_written((t, None)))
                        })
                }
                StmtKind::Spawn { .. } => true,
                _ => false,
            }
        });
        found
    }

    fn check_pii_egress(&mut self, subject: &str, branch: &str, _params: &[ParamDecl], stmts: &[Stmt]) {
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
                let passes_row =
                    external && target_params.get(i).is_some_and(|p| matches!(p.ty, ValueType::Resource { .. }));
                let (rname, fname, what) = match self.find_pii_in_expr(arg) {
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
                let kind = if self.spec.events.iter().any(|e| e.name == external_target) {
                    "event"
                } else {
                    "action"
                };
                self.report(
                    "PII_EGRESS",
                    subject,
                    Some(branch),
                    arg.loc,
                    &format!(
                        "PII egress violation: {} is passed to external system {} '{}'{}.",
                        what, kind, external_target, via
                    ),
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

    fn pii_fields_of_row(&self, arg: &Expr) -> Option<(String, String)> {
        let ValueType::Resource { res_idx: Some(ridx), .. } = arg.ty else { return None };
        let res = &self.spec.resources[ridx];
        let pii: Vec<&str> = res.fields.iter().filter(|f| f.is_pii).map(|f| f.name.as_str()).collect();
        (!pii.is_empty()).then(|| (res.name.clone(), pii.join(", ")))
    }

    /// Finds the first `pii` field read anywhere inside `e`, recursing into `RelCall`,
    /// `InGroup`, and `Quant` as well as field, unary, and binary expressions.
    fn find_pii_in_expr(&self, e: &Expr) -> Option<(String, String)> {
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
                self.find_pii_in_expr(target)
            }
            ExprKind::Unary { operand, .. } => self.find_pii_in_expr(operand),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.find_pii_in_expr(lhs).or_else(|| self.find_pii_in_expr(rhs))
            }
            ExprKind::RelCall { arg0, arg1, .. } => {
                self.find_pii_in_expr(arg0).or_else(|| self.find_pii_in_expr(arg1))
            }
            ExprKind::InGroup { actor, .. } => self.find_pii_in_expr(actor),
            ExprKind::Quant { body, .. } => self.find_pii_in_expr(body),
            _ => None,
        }
    }
}
