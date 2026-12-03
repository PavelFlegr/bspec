use std::collections::{HashMap, HashSet};

use crate::ast::*;

#[derive(Debug, Clone)]
pub struct OptChange {
    pub pass: String,
    pub target: String,
    pub description: String,
}

/// Runs all constraint-preserving flow & schema optimizations on a resolved `Spec`.
/// Returns the ordered list of transformations applied.
pub fn optimize_spec(spec: &mut Spec) -> Vec<OptChange> {
    let mut changes = Vec::new();

    // Precompute action -> system_idx lookup for cross-system call hoisting
    let action_sys: HashMap<String, Option<usize>> = spec
        .actions
        .iter()
        .map(|a| (a.name.clone(), a.system_idx))
        .collect();

    // Precompute resource names for canonical lock ordering
    let res_names: Vec<String> = spec.resources.iter().map(|r| r.name.clone()).collect();

    // 1. Optimize every action branch flow
    for act in &mut spec.actions {
        let owner_sys = act.system_idx;
        let params = act.params.clone();
        let act_name = act.name.clone();
        for br in &mut act.branches {
            if br.body.is_empty() {
                continue;
            }
            let target = format!("{} :: on {}", act_name, br.category.as_str());
            optimize_stmt_block(
                &target,
                owner_sys,
                &params,
                &action_sys,
                &res_names,
                &mut br.body,
                &mut changes,
            );
        }
    }

    // 2. Optimize every event handler flow
    for ev in &mut spec.events {
        let owner_sys = ev.system_idx;
        let params = ev.params.clone();
        let ev_name = ev.name.clone();
        for h in &mut ev.handlers {
            if h.body.is_empty() {
                continue;
            }
            let target = format!("{} :: on {}", ev_name, h.state_name);
            optimize_stmt_block(
                &target,
                owner_sys,
                &params,
                &action_sys,
                &res_names,
                &mut h.body,
                &mut changes,
            );
        }
    }

    // 3. Optimize indexes: synthesize missing B-tree indexes for unindexed/partial queries
    //    and prune strictly redundant non-unique prefix indexes.
    optimize_indexes(spec, &mut changes);

    changes
}

fn optimize_stmt_block(
    target: &str,
    owner_sys: Option<usize>,
    params: &[ParamDecl],
    action_sys: &HashMap<String, Option<usize>>,
    res_names: &[String],
    stmts: &mut Vec<Stmt>,
    changes: &mut Vec<OptChange>,
) {
    // Pass 1: Constant `if` folding + recursive optimization inside `if` / `for`
    let mut folded = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        match st.kind {
            StmtKind::If {
                cond,
                mut then_body,
                mut else_body,
            } => {
                if let ExprKind::BoolLit(b) = cond.kind {
                    changes.push(OptChange {
                        pass: "DEAD_CODE_ELIMINATION".to_string(),
                        target: target.to_string(),
                        description: format!("Folded constant `if {}` branch", b),
                    });
                    let mut chosen = if b { then_body } else { else_body };
                    optimize_stmt_block(target, owner_sys, params, action_sys, res_names, &mut chosen, changes);
                    folded.extend(chosen);
                } else {
                    optimize_stmt_block(target, owner_sys, params, action_sys, res_names, &mut then_body, changes);
                    optimize_stmt_block(target, owner_sys, params, action_sys, res_names, &mut else_body, changes);
                    folded.push(Stmt {
                        loc: st.loc,
                        kind: StmtKind::If {
                            cond,
                            then_body,
                            else_body,
                        },
                    });
                }
            }
            StmtKind::ForQuery {
                var_name,
                res_name,
                filter_cols,
                filter_values,
                mut body,
            } => {
                optimize_stmt_block(target, owner_sys, params, action_sys, res_names, &mut body, changes);
                folded.push(Stmt {
                    loc: st.loc,
                    kind: StmtKind::ForQuery {
                        var_name,
                        res_name,
                        filter_cols,
                        filter_values,
                        body,
                    },
                });
            }
            other => folded.push(Stmt { loc: st.loc, kind: other }),
        }
    }
    *stmts = folded;

    // Pass 2: Hoist cross-system calls out of `tx` blocks (eliminates CROSS_SYSTEM_TX)
    let mut hoisted = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        if let StmtKind::Tx { label, locks, body } = st.kind {
            let mut before = Vec::new();
            let mut keep = Vec::new();
            let mut after = Vec::new();
            let mut defined_in_tx: HashSet<String> = HashSet::new();
            for inner in body {
                let is_cross_call = match &inner.kind {
                    StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                        let csys = action_sys.get(callee).copied().flatten();
                        owner_sys.is_some() && csys.is_some() && owner_sys != csys
                    }
                    _ => false,
                };
                if is_cross_call {
                    let callee_name = match &inner.kind {
                        StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => callee.clone(),
                        _ => String::new(),
                    };
                    let uses_tx_local = stmt_uses_any(&inner, &defined_in_tx);
                    if !uses_tx_local && keep.is_empty() {
                        changes.push(OptChange {
                            pass: "HOIST_CROSS_SYSTEM_CALL".to_string(),
                            target: target.to_string(),
                            description: format!("Hoisted cross-system call '{}' before `tx`", callee_name),
                        });
                        before.push(inner);
                    } else {
                        changes.push(OptChange {
                            pass: "HOIST_CROSS_SYSTEM_CALL".to_string(),
                            target: target.to_string(),
                            description: format!("Hoisted cross-system call '{}' after `tx`", callee_name),
                        });
                        after.push(inner);
                    }
                } else {
                    collect_defined_vars(&inner, &mut defined_in_tx);
                    keep.push(inner);
                }
            }
            hoisted.extend(before);
            if !keep.is_empty() {
                hoisted.push(Stmt {
                    loc: st.loc,
                    kind: StmtKind::Tx {
                        label,
                        locks,
                        body: keep,
                    },
                });
            } else {
                changes.push(OptChange {
                    pass: "DEAD_CODE_ELIMINATION".to_string(),
                    target: target.to_string(),
                    description: "Removed empty `tx` block after hoisting".to_string(),
                });
            }
            hoisted.extend(after);
        } else {
            hoisted.push(st);
        }
    }
    *stmts = hoisted;

    // Pass 3: Absorb `spawn` immediately following a mutating `tx` into the `tx` (transactional outbox)
    let mut outboxed: Vec<Stmt> = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        let is_spawn = matches!(&st.kind, StmtKind::Spawn { .. });
        if is_spawn {
            if let Some(prev) = outboxed.last_mut() {
                if let StmtKind::Tx { ref mut body, ref label, .. } = prev.kind {
                    if block_has_mutation(body) {
                        let ev_name = match &st.kind {
                            StmtKind::Spawn { event_name, .. } => event_name.clone(),
                            _ => String::new(),
                        };
                        changes.push(OptChange {
                            pass: "OUTBOX_ABSORB_SPAWN".to_string(),
                            target: target.to_string(),
                            description: format!(
                                "Moved `spawn {}` inside preceding `tx` '{}' (transactional outbox)",
                                ev_name,
                                label.as_deref().unwrap_or("tx")
                            ),
                        });
                        body.push(st);
                        continue;
                    }
                }
            }
        }
        outboxed.push(st);
    }
    *stmts = outboxed;

    // Pass 4: Coalesce adjacent `tx` blocks into a single atomic `tx` (reduces round-trips & split-tx hazards)
    let mut coalesced: Vec<Stmt> = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        if let StmtKind::Tx {
            label: lbl2,
            locks: locks2,
            body: body2,
        } = st.kind
        {
            if let Some(prev) = coalesced.last_mut() {
                if let StmtKind::Tx {
                    label: ref mut lbl1,
                    locks: ref mut locks1,
                    body: ref mut body1,
                } = prev.kind
                {
                    let n1 = lbl1.clone().unwrap_or_else(|| "tx".to_string());
                    let n2 = lbl2.clone().unwrap_or_else(|| "tx".to_string());
                    changes.push(OptChange {
                        pass: "COALESCE_ADJACENT_TX".to_string(),
                        target: target.to_string(),
                        description: format!("Coalesced adjacent transactions '{}' and '{}' into one atomic `tx`", n1, n2),
                    });
                    for l in locks2 {
                        if !locks1.contains(&l) {
                            locks1.push(l);
                        }
                    }
                    body1.extend(body2);
                    continue;
                }
            }
            coalesced.push(Stmt {
                loc: st.loc,
                kind: StmtKind::Tx {
                    label: lbl2,
                    locks: locks2,
                    body: body2,
                },
            });
        } else {
            coalesced.push(st);
        }
    }
    *stmts = coalesced;

    // Pass 5: Canonicalize lock ordering inside every `tx locks(...)` (eliminates LOCK_ORDER_DEADLOCK)
    let mut local_types: HashMap<String, String> = HashMap::new();
    for p in params {
        if let ValueType::Resource { name, .. } = &p.ty {
            local_types.insert(p._name.clone(), name.clone());
        }
    }
    for st in stmts.iter_mut() {
        match &mut st.kind {
            StmtKind::Create { var_name: Some(v), res_name, .. }
            | StmtKind::Upsert { var_name: Some(v), res_name, .. }
            | StmtKind::Query { var_name: Some(v), res_name, .. } => {
                local_types.insert(v.clone(), res_name.clone());
            }
            StmtKind::Tx { locks, label, .. } if locks.len() > 1 => {
                let before = locks.clone();
                locks.sort_by(|a, b| {
                    let ra = local_types
                        .get(a)
                        .or_else(|| res_names.iter().find(|r| *r == a))
                        .map(|s| s.as_str())
                        .unwrap_or(a.as_str());
                    let rb = local_types
                        .get(b)
                        .or_else(|| res_names.iter().find(|r| *r == b))
                        .map(|s| s.as_str())
                        .unwrap_or(b.as_str());
                    ra.cmp(rb).then_with(|| a.cmp(b))
                });
                locks.dedup();
                if *locks != before {
                    changes.push(OptChange {
                        pass: "CANONICALIZE_LOCK_ORDER".to_string(),
                        target: target.to_string(),
                        description: format!(
                            "Reordered locks in `tx` '{}' from ({}) to canonical ({}) to prevent deadlocks",
                            label.as_deref().unwrap_or("tx"),
                            before.join(", "),
                            locks.join(", ")
                        ),
                    });
                }
            }
            _ => {}
        }
    }

    // Pass 6: Re-check pre-yield `assume x.state == ...` inside post-yield `tx` (eliminates TOCTOU_INTERLEAVING_BUG)
    let mut pre_yield_assumes: Vec<(String, Expr, SrcLoc)> = Vec::new();
    let mut seen_yield = false;
    for st in stmts.iter_mut() {
        match &mut st.kind {
            StmtKind::Assume { cond } if !seen_yield => {
                let mut vars = Vec::new();
                collect_state_vars(cond, &mut vars);
                for v in vars {
                    pre_yield_assumes.push((v, cond.clone(), st.loc));
                }
            }
            StmtKind::Call { .. } | StmtKind::LetCall { .. } => {
                seen_yield = true;
            }
            StmtKind::Tx { body, label, .. } if seen_yield && !pre_yield_assumes.is_empty() => {
                let mut already_checked: Vec<String> = Vec::new();
                for inner in body.iter() {
                    if let StmtKind::Assume { cond } = &inner.kind {
                        collect_state_vars(cond, &mut already_checked);
                    }
                }
                let mut to_insert: Vec<Stmt> = Vec::new();
                for inner in body.iter() {
                    let mv = match &inner.kind {
                        StmtKind::Assign { target_name, .. } => Some(target_name.as_str()),
                        StmtKind::Delete { target_name, by_key: None } => Some(target_name.as_str()),
                        _ => None,
                    };
                    if let Some(mv) = mv {
                        if !already_checked.iter().any(|v| v == mv) {
                            if let Some((_, cond_expr, cloc)) =
                                pre_yield_assumes.iter().find(|(v, _, _)| v == mv)
                            {
                                already_checked.push(mv.to_string());
                                to_insert.push(Stmt {
                                    loc: *cloc,
                                    kind: StmtKind::Assume {
                                        cond: cond_expr.clone(),
                                    },
                                });
                                changes.push(OptChange {
                                    pass: "RECHECK_UNDER_LOCK".to_string(),
                                    target: target.to_string(),
                                    description: format!(
                                        "Inserted post-yield `assume` re-check on '{}' inside `tx` '{}' to prevent TOCTOU race",
                                        mv,
                                        label.as_deref().unwrap_or("tx")
                                    ),
                                });
                            }
                        }
                    }
                }
                if !to_insert.is_empty() {
                    to_insert.append(body);
                    *body = to_insert;
                }
            }
            _ => {}
        }
    }

    // Pass 7: Dead pure query elimination (remove `let x = query ...` when `x` is never read)
    let mut used_vars: HashSet<String> = HashSet::new();
    for st in stmts.iter() {
        collect_used_vars(st, &mut used_vars);
    }
    let mut cleaned = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        if let StmtKind::Query {
            var_name: Some(ref v),
            ref res_name,
            ..
        } = st.kind
        {
            if !used_vars.contains(v) {
                changes.push(OptChange {
                    pass: "DEAD_CODE_ELIMINATION".to_string(),
                    target: target.to_string(),
                    description: format!("Removed unused read `let {} = query {}`", v, res_name),
                });
                continue;
            }
        }
        cleaned.push(st);
    }
    *stmts = cleaned;
}

fn optimize_indexes(spec: &mut Spec, changes: &mut Vec<OptChange>) {
    // Collect all queried column sets per resource
    let mut needed: Vec<(String, Vec<String>, SrcLoc)> = Vec::new();
    for act in &spec.actions {
        for br in &act.branches {
            collect_needed_indexes(&br.body, &mut needed);
        }
    }
    for ev in &spec.events {
        for h in &ev.handlers {
            collect_needed_indexes(&h.body, &mut needed);
        }
    }

    for (res_name, cols, loc) in needed {
        if cols.is_empty() {
            continue;
        }
        let Some(res) = spec.resources.iter_mut().find(|r| r.name == res_name) else {
            continue;
        };
        let mut uniq_cols = Vec::new();
        for c in cols {
            if !uniq_cols.contains(&c) {
                uniq_cols.push(c);
            }
        }
        let covered = res.indexes.iter().any(|ix| {
            let mut matched = 0usize;
            for c in &ix.columns {
                if uniq_cols.contains(c) {
                    matched += 1;
                } else {
                    break;
                }
            }
            matched == uniq_cols.len()
        });
        if !covered {
            changes.push(OptChange {
                pass: "AUTO_ADD_INDEX".to_string(),
                target: format!("resource {}", res.name),
                description: format!("Added `index ({})` to cover slow read", uniq_cols.join(", ")),
            });
            res.indexes.push(IndexDecl {
                is_unique: false,
                columns: uniq_cols,
                loc,
            });
        }
    }

    // Prune strictly redundant non-unique prefix indexes (e.g. `index (a)` when `index (a, b)` exists)
    for res in &mut spec.resources {
        let snapshot = res.indexes.clone();
        let mut keep = Vec::new();
        for (i, ix) in snapshot.iter().enumerate() {
            let redundant = !ix.is_unique
                && snapshot.iter().enumerate().any(|(j, other)| {
                    i != j
                        && other.columns.len() >= ix.columns.len()
                        && (other.columns.len() > ix.columns.len() || j < i || other.is_unique)
                        && other.columns.starts_with(&ix.columns)
                });
            if redundant {
                changes.push(OptChange {
                    pass: "PRUNE_REDUNDANT_INDEX".to_string(),
                    target: format!("resource {}", res.name),
                    description: format!(
                        "Removed redundant `index ({})` (already covered by a wider index)",
                        ix.columns.join(", ")
                    ),
                });
            } else {
                keep.push(ix.clone());
            }
        }
        res.indexes = keep;
    }
}

fn collect_needed_indexes(stmts: &[Stmt], out: &mut Vec<(String, Vec<String>, SrcLoc)>) {
    for st in stmts {
        match &st.kind {
            StmtKind::Query {
                res_name,
                filter_cols,
                ..
            } => out.push((res_name.clone(), filter_cols.clone(), st.loc)),
            StmtKind::ForQuery {
                res_name,
                filter_cols,
                body,
                ..
            } => {
                out.push((res_name.clone(), filter_cols.clone(), st.loc));
                collect_needed_indexes(body, out);
            }
            StmtKind::Tx { body, .. } => collect_needed_indexes(body, out),
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                collect_needed_indexes(then_body, out);
                collect_needed_indexes(else_body, out);
            }
            _ => {}
        }
    }
}

fn block_has_mutation(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| {
        matches!(
            s.kind,
            StmtKind::Assign { .. }
                | StmtKind::Create { .. }
                | StmtKind::Upsert { .. }
                | StmtKind::Delete { .. }
        )
    })
}

fn collect_defined_vars(st: &Stmt, out: &mut HashSet<String>) {
    match &st.kind {
        StmtKind::LetCall { var_name, .. } => {
            out.insert(var_name.clone());
        }
        StmtKind::Create { var_name: Some(v), .. }
        | StmtKind::Upsert { var_name: Some(v), .. }
        | StmtKind::Query { var_name: Some(v), .. } => {
            out.insert(v.clone());
        }
        StmtKind::Assign { target_name, .. } => {
            out.insert(target_name.clone());
        }
        _ => {}
    }
}

fn stmt_uses_any(st: &Stmt, vars: &HashSet<String>) -> bool {
    let mut used = HashSet::new();
    collect_used_vars(st, &mut used);
    used.iter().any(|v| vars.contains(v))
}

fn collect_used_vars(st: &Stmt, out: &mut HashSet<String>) {
    match &st.kind {
        StmtKind::LetCall { args, .. }
        | StmtKind::Call { args, .. }
        | StmtKind::Spawn { args, .. } => {
            for a in args {
                collect_expr_vars(a, out);
            }
        }
        StmtKind::Assign {
            target_name, value, ..
        } => {
            out.insert(target_name.clone());
            collect_expr_vars(value, out);
        }
        StmtKind::Create { fields, .. } | StmtKind::Upsert { fields, .. } => {
            for (_, v) in fields {
                collect_expr_vars(v, out);
            }
        }
        StmtKind::Delete { target_name, by_key } => {
            if let Some(k) = by_key {
                collect_expr_vars(k, out);
            } else {
                out.insert(target_name.clone());
            }
        }
        StmtKind::Return { value } => collect_expr_vars(value, out),
        StmtKind::Assume { cond } => collect_expr_vars(cond, out),
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            collect_expr_vars(cond, out);
            for s in then_body {
                collect_used_vars(s, out);
            }
            for s in else_body {
                collect_used_vars(s, out);
            }
        }
        StmtKind::Tx { locks, body, .. } => {
            for l in locks {
                out.insert(l.clone());
            }
            for s in body {
                collect_used_vars(s, out);
            }
        }
        StmtKind::ForQuery { body, .. } => {
            for s in body {
                collect_used_vars(s, out);
            }
        }
        StmtKind::Query { .. } => {}
    }
}

fn collect_expr_vars(e: &Expr, out: &mut HashSet<String>) {
    match &e.kind {
        ExprKind::Ident { name, .. } => {
            out.insert(name.clone());
        }
        ExprKind::Field { target, .. } => collect_expr_vars(target, out),
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_expr_vars(arg0, out);
            collect_expr_vars(arg1, out);
        }
        ExprKind::InGroup { actor, .. } => collect_expr_vars(actor, out),
        ExprKind::Unary { operand, .. } => collect_expr_vars(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_vars(lhs, out);
            collect_expr_vars(rhs, out);
        }
        ExprKind::Quant { body, .. } => collect_expr_vars(body, out),
        _ => {}
    }
}

fn collect_state_vars(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Field { target, field, .. } if field == "state" => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if !out.contains(name) {
                    out.push(name.clone());
                }
            }
        }
        ExprKind::Unary { operand, .. } => collect_state_vars(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_state_vars(lhs, out);
            collect_state_vars(rhs, out);
        }
        _ => {}
    }
}
