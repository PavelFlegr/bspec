//! Check 8: Production reliability — lock-order deadlock cycles, nested same-type locks,
//! dual-write outbox hazards, dangling foreign-key references, and unhandled callee faults.

use super::{collect_all_cycles, json_escape_str, nested_blocks, summary, walk_stmts, Verifier};
use crate::ast::*;

struct LockGraph {
    adj: Vec<Vec<usize>>,
    edge_flows: Vec<(usize, usize, String, SrcLoc)>,
    same_type_nested: Vec<(usize, String, SrcLoc)>,
}

struct LooseSpawn {
    event: String,
    via: Option<String>,
    loc: SrcLoc,
}

struct DeleteSite {
    res: usize,
    row: Option<String>,
    loc: SrcLoc,
    at: summary::PathPosition,
    /// Set when the delete happens inside a `call`ed action rather than directly in the caller:
    /// the callee already checked its own commit unit, so the caller only reports a dangling
    /// reference when the caller itself creates/upserts/re-points a referencing row after it in
    /// the same `tx` without a later covering cascade.
    from_callee: bool,
}

struct CommitUnitDeletes<'u> {
    unit: &'u [Stmt],
    deletes: Vec<DeleteSite>,
    cascades: Vec<summary::CascadeSite>,
    reattaches: Vec<summary::ReattachSite>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct HeldLock {
    res: usize,
    row: Option<String>,
}

#[derive(Clone, PartialEq, Eq)]
enum LockEventKind {
    Order(usize, usize),
    SameTypeNested(usize),
    Unresolved(String),
}

#[derive(Clone)]
struct LockEvent {
    kind: LockEventKind,
    via: String,
    loc: SrcLoc,
}

#[derive(Default)]
struct LockWalk {
    call_stack: Vec<String>,
    memo: std::collections::HashMap<(String, Vec<HeldLock>), Vec<LockEvent>>,
    cut_by_cycle: bool,
}

impl<'a> Verifier<'a> {
    pub(super) fn verify_reliability_checks(&mut self) {
        let n_res = self.spec.resources.len();
        let mut locks = LockGraph {
            adj: vec![Vec::new(); n_res],
            edge_flows: Vec::new(),
            same_type_nested: Vec::new(),
        };
        let mut lock_walk = LockWalk::default();

        let mut all_flows: Vec<(String, String, Vec<ParamDecl>, Vec<Stmt>)> = Vec::new();
        for (aidx, act) in self.spec.actions.iter().enumerate() {
            for (br, stmts) in act.branches.iter().zip(self.summary.branch_stmts_effects_last(aidx)) {
                if stmts.is_empty() {
                    continue;
                }
                let bl = Self::branch_label(br);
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

            // 8a. Lock-ordering edges.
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
                    LockEventKind::Unresolved(name) => self.report_inconclusive(
                        subject,
                        Some(branch_label),
                        ev.loc,
                        &format!("lock-order (unresolved lock '{}')", name),
                    ),
                }
            }

            // 8b. Dual-write / missing transactional outbox check.
            if self.flow_commits_writes(body) {
                let mut outside_spawns: Vec<LooseSpawn> = Vec::new();
                self.collect_loose_spawns(body, None, &mut outside_spawns);
                for LooseSpawn { event: ev_name, via, loc: sloc } in outside_spawns {
                    let (published, fix) = match &via {
                        None => (String::new(), format!("move `spawn {}` into the `tx` body that writes", ev_name)),
                        Some(callee) => (
                            format!(" by '{}'", callee),
                            format!("call '{}' inside the `tx` that writes", callee),
                        ),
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

            // 8c. Dangling foreign-key reference check on `delete`.
            self.check_dangling_deletes(subject, branch_label, &rows, body);
        }

        // Report every distinct cycle in the global lock-acquisition graph.
        for cyc in collect_all_cycles(&locks.adj) {
            let names: Vec<&str> = cyc
                .iter()
                .map(|&i| self.spec.resources[i].name.as_str())
                .collect();
            let path = names.join(" -> ");
            let mut flows_involved: Vec<String> = Vec::new();
            let mut rep_loc = self.spec.resources[cyc[0]].loc;
            for w in cyc.windows(2) {
                if let Some((_, _, fl, loc)) = locks.edge_flows.iter().find(|(u, v, _, _)| *u == w[0] && *v == w[1]) {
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
        }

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

        // 8d. Unhandled callee custom fault propagation.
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

    fn resolve_lock(&self, rows: &[(String, usize)], name: &str) -> Option<HeldLock> {
        if let Some(res) = Self::row_var_res(rows, name) {
            return Some(HeldLock { res, row: Some(name.to_string()) });
        }
        let res = self.spec.resources.iter().position(|r| r.name == name)?;
        Some(HeldLock { res, row: None })
    }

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
                        if now_held.iter().any(|h| h.res == lock.res && h.row.is_none()) || now_held.contains(&lock) {
                            continue;
                        }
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

    /// Maps every held lock into the callee's parameter namespace (when a caller passes
    /// the same locked row `a` for multiple callee parameters `call Sub(a, a)`, *every* matching
    /// parameter is marked held so re-locking either parameter inside `Sub` is recognized as a
    /// no-op re-lock rather than `SameTypeNested`).
    fn callee_lock_events(&self, callee: &str, args: &[Expr], held: &[HeldLock], walk: &mut LockWalk) -> Vec<LockEvent> {
        let Some(callee_act) = self.spec.actions.iter().find(|a| a.name == callee) else { return Vec::new() };
        if walk.call_stack.iter().any(|c| c == callee) {
            walk.cut_by_cycle = true;
            return Vec::new();
        }
        let mut held_in_callee: Vec<HeldLock> = Vec::new();
        for h in held {
            let Some(var) = &h.row else {
                held_in_callee.push(HeldLock { res: h.res, row: None });
                continue;
            };
            let matched_params: Vec<String> = args
                .iter()
                .zip(&callee_act.params)
                .filter_map(|(arg, param)| match &arg.kind {
                    ExprKind::Ident { name, .. } if name == var => Some(param.name.clone()),
                    _ => None,
                })
                .collect();
            if matched_params.is_empty() {
                held_in_callee.push(HeldLock { res: h.res, row: Some("<caller row>".to_string()) });
            } else {
                for param_name in matched_params {
                    held_in_callee.push(HeldLock { res: h.res, row: Some(param_name) });
                }
            }
        }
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

        let mut events: Vec<LockEvent> = Vec::new();
        for mut ev in raw {
            if !events.iter().any(|e| e.kind == ev.kind) {
                ev.via = format!(" -> {}{}", callee, ev.via);
                events.push(ev);
            }
        }
        if !walk.cut_by_cycle {
            walk.memo.insert(key, events.clone());
        }
        walk.cut_by_cycle |= outer_cut;
        events
    }

    fn flow_commits_writes(&self, body: &[Stmt]) -> bool {
        let mut calls_writer = false;
        walk_stmts(body, &mut |st| {
            if let StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } = &st.kind {
                calls_writer |= self.summary.action_named(self.spec, callee).is_some_and(|c| c.commits_writes());
            }
        });
        calls_writer || Self::stmts_have_tx_write(body)
    }

    fn collect_loose_spawns(&self, stmts: &[Stmt], in_writing_tx: Option<bool>, out: &mut Vec<LooseSpawn>) {
        for st in stmts {
            match &st.kind {
                StmtKind::Spawn { event_name, .. } if in_writing_tx != Some(true) => {
                    out.push(LooseSpawn { event: event_name.clone(), via: None, loc: st.loc })
                }
                StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } if in_writing_tx != Some(true) => {
                    let Some(callee_summary) = self.summary.action_named(self.spec, callee) else { continue };
                    for &e in &callee_summary.loose_spawns {
                        out.push(LooseSpawn {
                            event: self.spec.events[e].name.clone(),
                            via: Some(callee.clone()),
                            loc: st.loc,
                        });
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

    fn check_dangling_deletes(&mut self, subject: &str, branch: &str, rows: &[(String, usize)], stmts: &[Stmt]) {
        for st in stmts {
            match &st.kind {
                StmtKind::Tx { .. } | StmtKind::Delete { .. } => {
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

    fn report_dangling_refs(&mut self, subject: &str, branch: &str, unit: &CommitUnitDeletes) {
        let mut reported: Vec<(usize, usize, usize, usize, usize)> = Vec::new();
        for site in &unit.deletes {
            let del_name = self.spec.resources[site.res].name.clone();
            let mut dangling: Vec<(usize, usize, String, String)> = Vec::new();
            for (other_idx, other_r) in self.spec.resources.iter().enumerate() {
                for (fidx, f) in other_r.fields.iter().enumerate() {
                    if !matches!(f.ty, ValueType::Resource { res_idx: Some(ri), .. } if ri == site.res) {
                        continue;
                    }
                    if site.from_callee {
                        let caller_reattaches = unit.reattaches.iter().any(|r| {
                            r.may_reattach_to(other_idx, fidx, site.row.as_deref(), unit.unit)
                                && (r.at.comes_after(&site.at) || r.at.shares_loop_with(&site.at))
                        });
                        if !caller_reattaches {
                            continue;
                        }
                    }
                    let covered = unit.cascades.iter().any(|c| {
                        c.at.runs_whenever(&site.at)
                            && c.referencing == other_idx
                            && match &c.target {
                                None => c.detach.is_none(),
                                Some(target) => {
                                    c.field == fidx
                                        && site.row.as_ref() == Some(target)
                                        && match &c.detach {
                                            None => true,
                                            Some(summary::DetachTarget::SelfRow) => unit
                                                .deletes
                                                .iter()
                                                .all(|d| d.res != site.res || (d.row.is_some() && d.row == site.row)),
                                            Some(summary::DetachTarget::OtherRow(other)) => unit
                                                .deletes
                                                .iter()
                                                .all(|d| d.res != site.res || d.row.as_deref().is_some_and(|r| r != other)),
                                        }
                                }
                            }
                    });
                    if !covered {
                        dangling.push((other_idx, fidx, other_r.name.clone(), f.name.clone()));
                    }
                }
            }
            for (other_idx, fidx, other_name, fname) in dangling {
                let dedup_key = (site.loc.file, site.loc.line, site.loc.col, other_idx, fidx);
                if reported.contains(&dedup_key) {
                    continue;
                }
                reported.push(dedup_key);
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

    fn commit_unit_deletes<'u>(&self, rows: &[(String, usize)], unit: &'u [Stmt]) -> CommitUnitDeletes<'u> {
        let mut deletes = Vec::new();
        summary::walk_positions(unit, &mut |st, at| match &st.kind {
            StmtKind::Delete { target_name, by_key } => {
                let (res, row) = if by_key.is_some() {
                    (self.spec.resources.iter().position(|r| r.name == *target_name), None)
                } else {
                    (Self::row_var_res(rows, target_name), Some(target_name.clone()))
                };
                if let Some(res) = res {
                    deletes.push(DeleteSite { res, row, loc: st.loc, at: at.clone(), from_callee: false });
                }
            }
            StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                let Some(cidx) = self.spec.actions.iter().position(|a| a.name == *callee) else { return };
                let callee_params = &self.spec.actions[cidx].params;
                for &del_ref in &self.summary.actions[cidx].deletes {
                    let Some(res) = summary::row_type(self.spec, callee_params, del_ref) else { continue };
                    let row = match del_ref {
                        summary::RowRef::Param(i) => match args.get(i).map(|a| &a.kind) {
                            Some(ExprKind::Ident { name, .. }) if Self::row_var_res(rows, name).is_some() => Some(name.clone()),
                            _ => None,
                        },
                        _ => None,
                    };
                    deletes.push(DeleteSite { res, row, loc: st.loc, at: at.clone(), from_callee: true });
                }
            }
            _ => {}
        });
        CommitUnitDeletes {
            unit,
            deletes,
            cascades: self.summary.cascade_sites(self.spec, rows, unit),
            reattaches: self.summary.reattach_sites(self.spec, rows, unit),
        }
    }
}
