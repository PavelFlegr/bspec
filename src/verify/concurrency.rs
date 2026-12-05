//! Check 4: Idempotency (transactional boundaries, key propagation, split-tx hazards,
//! event dispatch idempotency, and natural idempotency) and concurrent write races.

use super::{json_escape_str, summary, symexec, walk_stmts, Verifier};
use crate::ast::*;

/// Flows named in a write-race message.
const MAX_LISTED_FLOWS: usize = 5;

struct CellWriter {
    first_write: usize,
    first_unlocked_write: Option<usize>,
}

impl CellWriter {
    fn representative(&self) -> usize {
        self.first_unlocked_write.unwrap_or(self.first_write)
    }
}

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

enum DispatchIdempotency {
    NoOpOnRedelivery,
    SplitTx(summary::TxSequence),
    NotShown,
}

impl<'a> Verifier<'a> {
    pub(super) fn verify_idempotency_and_races(&mut self) {
        let mut all_writes: Vec<FlowWrite> = Vec::new();
        let summary = std::rc::Rc::clone(&self.summary);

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
                let br_label = Self::branch_label(br);
                let effects = summary.branch(aidx, bidx);
                let stmts = effects.stmts();
                if stmts.is_empty() {
                    continue;
                }
                let flow_label = format!("{} :: {}", act_name, br_label);
                let mut local_writes = Vec::new();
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
                    &[],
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
                        self.report_split_tx_key_hazard("Action", &act_name, &br_label, br.loc, k, stmts);
                    } else {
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
                    &[],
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
    fn scan_flow_stmts<'e>(
        &mut self,
        subject: &str,
        branch: Option<&str>,
        flow_label: &str,
        owner_sys: Option<usize>,
        owner_sys_name: &str,
        params: &[ParamDecl],
        rows: &[(String, usize)],
        stmts: &'e [Stmt],
        active_tx: Option<&str>,
        active_locks: &[String],
        enclosing_guards: &[&'e Expr],
        enclosing_filtered: &[(String, String)],
        is_idem: bool,
        caller_idem_key: Option<&str>,
        writes_out: &mut Vec<(String, String, String, bool, bool, SrcLoc)>,
    ) {
        let mut local_guards: Vec<&'e Expr> = enclosing_guards.to_vec();
        let mut local_filtered: Vec<(String, String)> = enclosing_filtered.to_vec();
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
                        &local_guards,
                        &local_filtered,
                        is_idem,
                        caller_idem_key,
                        writes_out,
                    );
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let mut branch_guards = local_guards.clone();
                    branch_guards.push(cond);
                    self.scan_flow_stmts(
                        subject, branch, flow_label, owner_sys, owner_sys_name, params, rows,
                        then_body, active_tx, active_locks, &branch_guards, &local_filtered, is_idem, caller_idem_key, writes_out,
                    );
                    self.scan_flow_stmts(
                        subject, branch, flow_label, owner_sys, owner_sys_name, params, rows,
                        else_body, active_tx, active_locks, &branch_guards, &local_filtered, is_idem, caller_idem_key, writes_out,
                    );
                }
                StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                    if let Some(target_act) = self.spec.actions.iter().find(|a| a.name == *callee) {
                        let target_is_idem = target_act.idempotent;
                        let target_idem_key = target_act.idempotency_key.clone();
                        let target_key_idx = target_idem_key
                            .as_ref()
                            .and_then(|k| target_act.params.iter().position(|p| &p.name == k));

                        if let Some(tx_name) = active_tx {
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
                                let caller_label = if owner_sys_name.is_empty() { subject } else { owner_sys_name };
                                self.report(
                                    "CROSS_SYSTEM_TX",
                                    subject,
                                    branch,
                                    st.loc,
                                    &format!(
                                        "Cross-system call '{}' ({}) inside transaction '{}' of '{}'. Move remote calls outside `tx` or use an outbox `spawn`.",
                                        path, remote_sys_name, tx_name, caller_label
                                    ),
                                    Some(format!(
                                        "{{\"tx\":{},\"caller_system\":{},\"callee\":{},\"call_path\":{},\"callee_system\":{}}}",
                                        json_escape_str(tx_name),
                                        json_escape_str(caller_label),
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
                            .and_then(|k| ev.params.iter().position(|p| &p.name == k));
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
                    let target_ridx = Self::row_var_res(rows, target_name);
                    let res_name = self.row_var_res_name(rows, target_name);
                    let is_rmw = Self::expr_reads_field(value, target_name, field_name)
                        || target_ridx.is_some_and(|ridx| expr_reads_res_field(value, ridx, field_name))
                        || target_ridx
                            .is_some_and(|ridx| local_guards.iter().any(|c| expr_reads_res_field(c, ridx, field_name)))
                        || local_filtered.iter().any(|(v, f)| v == target_name && f == field_name);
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
                StmtKind::ForQuery { var_name, filter_cols, body, .. } => {
                    let mut loop_filtered = local_filtered.clone();
                    for col in filter_cols {
                        loop_filtered.push((var_name.clone(), col.clone()));
                    }
                    self.scan_flow_stmts(
                        subject, branch, flow_label, owner_sys, owner_sys_name, params, rows,
                        body, active_tx, active_locks, &local_guards, &loop_filtered, is_idem, caller_idem_key, writes_out,
                    );
                }
                StmtKind::Assume { cond } => {
                    local_guards.push(cond);
                }
                StmtKind::Query { var_name: Some(var_name), filter_cols, .. } => {
                    for col in filter_cols {
                        local_filtered.push((var_name.clone(), col.clone()));
                    }
                }
                StmtKind::Return { .. } | StmtKind::ReturnQuery { .. } | StmtKind::Query { var_name: None, .. } | StmtKind::FnCall { .. } => {}
            }
        }
    }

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
                    if Self::assigns_state_anywhere(std::slice::from_ref(st), primary_var) {
                        found = None;
                    }
                }
                _ => {}
            }
        }
        found
    }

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
        let Some(transition_at) = stmts.iter().rposition(|st| Self::assigns_state_anywhere(std::slice::from_ref(st), primary_var))
        else {
            return DispatchIdempotency::NotShown;
        };
        if self.has_side_effects(&stmts[..transition_at]) {
            return DispatchIdempotency::SplitTx(summary::sequential_txs(self.spec, &self.summary, stmts));
        }
        DispatchIdempotency::NoOpOnRedelivery
    }

    fn other_state_writes(&self, eidx: usize, hidx: usize, primary_var: &str) -> bool {
        let ev = &self.spec.events[eidx];
        let Some(primary) = ev.params.iter().position(|p| p.name == primary_var) else { return true };
        let Some(primary_type) = summary::row_type(self.spec, &ev.params, summary::RowRef::Param(primary)) else { return true };
        let effects = self.summary.summarize_branch(self.spec, &ev.params, self.summary.handler(eidx, hidx));
        let is_primary_type = |row| summary::row_type(self.spec, &ev.params, row) == Some(primary_type);
        effects.writes.iter().any(|&(row, cell)| cell == symexec::Cell::State && row != summary::RowRef::Param(primary) && is_primary_type(row))
            || effects.later_writes.iter().any(|&(row, cell)| cell == symexec::Cell::State && is_primary_type(row))
    }

    fn has_return(stmts: &[Stmt]) -> bool {
        let mut found = false;
        walk_stmts(stmts, &mut |st| found |= matches!(st.kind, StmtKind::Return { .. }));
        found
    }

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
}

fn expr_reads_res_field(e: &Expr, target_ridx: usize, field: &str) -> bool {
    match &e.kind {
        ExprKind::Field { target, field: f, res_idx, .. } => {
            (*res_idx == Some(target_ridx) && f == field) || expr_reads_res_field(target, target_ridx, field)
        }
        ExprKind::Unary { operand, .. } => expr_reads_res_field(operand, target_ridx, field),
        ExprKind::Binary { lhs, rhs, .. } => {
            expr_reads_res_field(lhs, target_ridx, field) || expr_reads_res_field(rhs, target_ridx, field)
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            expr_reads_res_field(arg0, target_ridx, field) || expr_reads_res_field(arg1, target_ridx, field)
        }
        ExprKind::InGroup { actor, .. } => expr_reads_res_field(actor, target_ridx, field),
        ExprKind::Quant { body, .. } => expr_reads_res_field(body, target_ridx, field),
        _ => false,
    }
}
