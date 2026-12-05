//! Check 7 (B-tree leftmost-prefix index coverage) and Check 9 (operational reliability:
//! downstream timeout budgets, transitive retry amplification, and N+1 loops).

use super::{json_escape_str, summary, walk_stmts, Verifier};
use crate::ast::*;

#[derive(Clone)]
struct RetryChain {
    amp: u64,
    path: Vec<String>,
}

impl<'a> Verifier<'a> {
    /* ---- Check 7: Column Indexing & Slow-Read Detection ---- */

    pub(super) fn verify_indexes_and_reads(&mut self) {
        let mut queries: Vec<(String, String, String, Vec<String>, SrcLoc)> = Vec::new();
        for act in &self.spec.actions {
            for br in &act.branches {
                if br.body.is_empty() {
                    continue;
                }
                let bl = Self::branch_label(br);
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

            let mut best_matched = 0usize;
            let mut best_idx_cols: Option<Vec<String>> = None;
            for ix in &res.indexes {
                let mut matched = 0usize;
                for col in &ix.columns {
                    if uniq_cols.contains(col) {
                        matched += 1;
                    } else {
                        break;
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

    /// Collects secondary-index queries (`query` and `for ... in query`). Primary-key `delete R
    /// by(key)` looks up the row by primary key rather than scanning secondary columns.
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
                }
                | StmtKind::ReturnQuery {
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

    /* ---- Check 9: Operational Reliability (Timeout Budgets, Retry Storms, N+1 Loops) ---- */

    pub(super) fn verify_operational_checks(&mut self) {
        // 9a. Timeout budget inversion (`caller.timeout_ms <= critical_path_ms`).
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
                let summary::CriticalPath { ms: crit_ms, chain } = summary::body_critical_path_of(self.spec, &summary, stmts);
                if crit_ms > 0 && caller_to <= crit_ms {
                    let bl = Self::branch_label(br);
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

        // 9b. Retry amplification across transitive call chains.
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
            let mut cut_by_cycle = false;
            let mut steps = 0usize;
            let worst = worst_retry_chains(&root, &dedup_edges, &mut memo, &mut Vec::new(), &mut cut_by_cycle, &mut steps);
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

        // 9c. N+1 query / RPC / tx inside `for ... in query` loops.
        for aidx in 0..self.spec.actions.len() {
            if self.out_of_time() {
                return;
            }
            let act_name = self.spec.actions[aidx].name.clone();
            let branches = self.spec.actions[aidx].branches.clone();
            for br in &branches {
                let bl = Self::branch_label(br);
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
}

const MAX_RETRY_WALK_STEPS: usize = 10_000;

fn worst_retry_chains(
    node: &str,
    edges: &[(String, String, u32, SrcLoc)],
    memo: &mut std::collections::HashMap<String, [Option<RetryChain>; 3]>,
    on_stack: &mut Vec<String>,
    cut_by_cycle: &mut bool,
    steps: &mut usize,
) -> [Option<RetryChain>; 3] {
    if let Some(known) = memo.get(node) {
        return known.clone();
    }
    if *steps >= MAX_RETRY_WALK_STEPS {
        *cut_by_cycle = true;
        return [Some(RetryChain { amp: 1, path: Vec::new() }), None, None];
    }
    *steps += 1;
    let outer_cut = std::mem::replace(cut_by_cycle, false);
    on_stack.push(node.to_string());
    let mut best: [Option<RetryChain>; 3] = [Some(RetryChain { amp: 1, path: Vec::new() }), None, None];
    for (_, callee, retries, _) in edges.iter().filter(|(u, _, _, _)| u == node) {
        if on_stack.contains(callee) {
            *cut_by_cycle = true;
            continue;
        }
        let below = worst_retry_chains(callee, edges, memo, on_stack, cut_by_cycle, steps);
        for (hops_below, chain) in below.iter().enumerate() {
            let Some(chain) = chain else { continue };
            let hops = (hops_below + usize::from(*retries > 0)).min(2);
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
    if !*cut_by_cycle {
        memo.insert(node.to_string(), best.clone());
    }
    *cut_by_cycle |= outer_cut;
    best
}
