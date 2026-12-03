use std::collections::{HashMap, HashSet};

use crate::ast::*;
use crate::verify::VerifyFinding;

#[derive(Debug, Clone)]
pub struct OptChange {
    pub pass: String,
    pub target: String,
    pub description: String,
}

/// Runs the flow & schema rewrites on a `Spec`. Returns the ordered list of transformations applied.
///
/// The rewrites are heuristics: callers must re-run resolve + sema + verify on the result and
/// reject it when `findings_introduced` reports anything (see `main.rs` and `web.rs`).
pub fn optimize_spec(spec: &mut Spec) -> Vec<OptChange> {
    let mut changes = Vec::new();

    // Precompute action -> system_idx lookup for cross-system call hoisting
    let spec_names = SpecNames {
        action_sys: spec.actions.iter().map(|a| (a.name.clone(), a.system_idx)).collect(),
        resources: spec.resources.iter().map(|r| r.name.clone()).collect(),
        returned_resource: spec
            .actions
            .iter()
            .filter_map(|a| match &a.return_type {
                Some(ValueType::Resource { name, .. }) => Some((a.name.clone(), name.clone())),
                _ => None,
            })
            .collect(),
    };

    // 1. Optimize every action branch flow
    for act in &mut spec.actions {
        let owner_sys = act.system_idx;
        let act_name = act.name.clone();
        for br in &mut act.branches {
            if br.body.is_empty() {
                continue;
            }
            let target = format!("{} :: on {}", act_name, br.category.as_str());
            optimize_stmt_block(&target, owner_sys, &spec_names, &mut br.body, &mut changes);
            let mut local_types = resource_typed_params(&act.params);
            canonicalize_lock_order(&target, &spec_names, &mut br.body, &mut local_types, &mut changes);
        }
    }

    // 2. Optimize every event handler flow
    for ev in &mut spec.events {
        let owner_sys = ev.system_idx;
        let ev_name = ev.name.clone();
        for h in &mut ev.handlers {
            if h.body.is_empty() {
                continue;
            }
            let target = format!("{} :: on {}", ev_name, h.state_name);
            optimize_stmt_block(&target, owner_sys, &spec_names, &mut h.body, &mut changes);
            let mut local_types = resource_typed_params(&ev.params);
            canonicalize_lock_order(&target, &spec_names, &mut h.body, &mut local_types, &mut changes);
        }
    }

    // 3. Optimize indexes: synthesize missing B-tree indexes for unindexed/partial queries
    //    and prune strictly redundant non-unique prefix indexes.
    optimize_indexes(spec, &mut changes);

    changes
}

/// Findings present after an optimization that were not present before it, compared by
/// kind and subject. A non-empty result means the rewrite must be rejected.
pub fn findings_introduced<'a>(before: &[VerifyFinding], after: &'a [VerifyFinding]) -> Vec<&'a VerifyFinding> {
    after
        .iter()
        .filter(|a| !before.iter().any(|b| b.kind == a.kind && b.subject == a.subject))
        .collect()
}

/// Spec-level lookups the flow rewrites need.
struct SpecNames {
    /// Action name -> owning system index.
    action_sys: HashMap<String, Option<usize>>,
    /// Declared resource names (a `tx locks(Account)` entry may name a whole table).
    resources: HashSet<String>,
    /// Action name -> resource type it returns (types `let x = call ...` bindings).
    returned_resource: HashMap<String, String>,
}

fn optimize_stmt_block(
    target: &str,
    owner_sys: Option<usize>,
    names: &SpecNames,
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
                    optimize_stmt_block(target, owner_sys, names, &mut chosen, changes);
                    folded.extend(chosen);
                } else {
                    optimize_stmt_block(target, owner_sys, names, &mut then_body, changes);
                    optimize_stmt_block(target, owner_sys, names, &mut else_body, changes);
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
                optimize_stmt_block(target, owner_sys, names, &mut body, changes);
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

    // Pass 2: Hoist cross-system calls out of `tx` blocks (eliminates CROSS_SYSTEM_TX).
    // Only calls at the very start or very end of the tx move, so no other statement is
    // reordered relative to them and every call result is still defined before its uses.
    // A call whose arguments read fields of a locked row stays: moved out, it would read
    // the row without holding the lock.
    let mut hoisted = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        if let StmtKind::Tx { label, locks, mut body } = st.kind {
            let is_cross = |s: &Stmt| {
                is_cross_system_call(s, owner_sys, &names.action_sys) && !call_reads_locked_fields(s, &locks, &names.resources)
            };
            let leading = body.iter().take_while(|s| is_cross(s)).count();
            let trailing = body[leading..].iter().rev().take_while(|s| is_cross(s)).count();
            let after: Vec<Stmt> = body.split_off(body.len() - trailing);
            let before: Vec<Stmt> = body.drain(..leading).collect();
            for (moved, place) in before.iter().map(|s| (s, "before")).chain(after.iter().map(|s| (s, "after"))) {
                changes.push(OptChange {
                    pass: "HOIST_CROSS_SYSTEM_CALL".to_string(),
                    target: target.to_string(),
                    description: format!("Hoisted cross-system call '{}' {} `tx`", callee_of(moved), place),
                });
            }
            hoisted.extend(before);
            if !body.is_empty() {
                hoisted.push(Stmt {
                    loc: st.loc,
                    kind: StmtKind::Tx { label, locks, body },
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
                    *lbl1 = combine_tx_labels(lbl1.take(), lbl2);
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

    // Pass 5: Re-check pre-yield `assume x.state == ...` inside post-yield `tx` (eliminates TOCTOU_INTERLEAVING_BUG)
    recheck_assumes_under_lock(target, stmts, changes);

    // Pass 6: Dead pure query elimination (remove `let x = query ...` when `x` is never read)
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

fn is_cross_system_call(st: &Stmt, owner_sys: Option<usize>, action_sys: &HashMap<String, Option<usize>>) -> bool {
    let callee = match &st.kind {
        StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => callee,
        _ => return false,
    };
    let callee_sys = action_sys.get(callee).copied().flatten();
    owner_sys.is_some() && callee_sys.is_some() && owner_sys != callee_sys
}

/// True if a call argument reads a field (`acc.balance`, `acc.state`) of a row named in `locks`.
/// Passing the row itself (its identity) or other values does not read locked data. A lock on
/// a whole resource type covers rows of any variable, so then every field read counts.
fn call_reads_locked_fields(st: &Stmt, locks: &[String], resource_names: &HashSet<String>) -> bool {
    let args = match &st.kind {
        StmtKind::Call { args, .. } | StmtKind::LetCall { args, .. } => args,
        _ => return false,
    };
    let locks_whole_table = locks.iter().any(|l| resource_names.contains(l));
    args.iter().any(|arg| expr_reads_field_of(arg, &|row| locks_whole_table || locks.iter().any(|l| l == row)))
}

/// True if `e` reads a field of a row variable for which `is_locked` holds.
fn expr_reads_field_of(e: &Expr, is_locked: &dyn Fn(&str) -> bool) -> bool {
    let reads = |e: &Expr| expr_reads_field_of(e, is_locked);
    match &e.kind {
        ExprKind::Field { target, .. } => {
            matches!(&target.kind, ExprKind::Ident { name, .. } if is_locked(name)) || reads(target)
        }
        ExprKind::RelCall { arg0, arg1, .. } => reads(arg0) || reads(arg1),
        ExprKind::InGroup { actor, .. } => reads(actor),
        ExprKind::Unary { operand, .. } => reads(operand),
        ExprKind::Binary { lhs, rhs, .. } => reads(lhs) || reads(rhs),
        ExprKind::Quant { body, .. } => reads(body),
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => false,
    }
}

fn callee_of(st: &Stmt) -> &str {
    match &st.kind {
        StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => callee,
        _ => "",
    }
}

/// The merged tx keeps both labels so findings and generated source still name it.
fn combine_tx_labels(first: Option<String>, second: Option<String>) -> Option<String> {
    match (first, second) {
        (Some(a), Some(b)) if a != b => Some(format!("{}+{}", a, b)),
        (a, b) => a.or(b),
    }
}

fn resource_typed_params(params: &[ParamDecl]) -> HashMap<String, String> {
    params
        .iter()
        .filter_map(|p| match &p.ty {
            ValueType::Resource { name, .. } => Some((p._name.clone(), name.clone())),
            _ => None,
        })
        .collect()
}

/// Sorts `tx locks(...)` by resource type (stable, so same-type locks keep their order),
/// recursing into nested blocks. This gives every flow the same type-level acquisition
/// order, which is what LOCK_ORDER_DEADLOCK checks. Rows of the same type inside one
/// `locks(from, to)` need no reordering: the language acquires them in primary-key order.
///
/// `local_types` maps in-scope variables to their resource type. It follows the language's
/// scoping: `if` and `for` bodies get their own copy (their bindings must not leak into
/// sibling blocks), while `tx` bodies share it (`tx` is not a lexical scope).
fn canonicalize_lock_order(
    target: &str,
    names: &SpecNames,
    stmts: &mut [Stmt],
    local_types: &mut HashMap<String, String>,
    changes: &mut Vec<OptChange>,
) {
    for st in stmts.iter_mut() {
        match &mut st.kind {
            StmtKind::Create { var_name: Some(v), res_name, .. }
            | StmtKind::Upsert { var_name: Some(v), res_name, .. }
            | StmtKind::Query { var_name: Some(v), res_name, .. } => {
                local_types.insert(v.clone(), res_name.clone());
            }
            StmtKind::LetCall { var_name, callee, .. } => match names.returned_resource.get(callee) {
                Some(res_name) => {
                    local_types.insert(var_name.clone(), res_name.clone());
                }
                // Rebinding to a non-resource value shadows any earlier row variable.
                None => {
                    local_types.remove(var_name);
                }
            },
            StmtKind::ForQuery { var_name, res_name, body, .. } => {
                let mut body_types = local_types.clone();
                body_types.insert(var_name.clone(), res_name.clone());
                canonicalize_lock_order(target, names, body, &mut body_types, changes);
            }
            StmtKind::If { then_body, else_body, .. } => {
                canonicalize_lock_order(target, names, then_body, &mut local_types.clone(), changes);
                canonicalize_lock_order(target, names, else_body, &mut local_types.clone(), changes);
            }
            StmtKind::Tx { locks, label, body } => {
                if locks.len() > 1 {
                    let before = locks.clone();
                    // A lock is either a resource-typed variable or a resource name itself.
                    let lock_type = |lock: &String| local_types.get(lock).cloned().unwrap_or_else(|| lock.clone());
                    locks.sort_by_key(lock_type);
                    locks.dedup();
                    if *locks != before {
                        changes.push(OptChange {
                            pass: "CANONICALIZE_LOCK_ORDER".to_string(),
                            target: target.to_string(),
                            description: format!(
                                "Reordered locks in `tx` '{}' from ({}) to ({}) so resource types are acquired in one global order (rows of one type in a single `locks(...)` are acquired in key order)",
                                label.as_deref().unwrap_or("tx"),
                                before.join(", "),
                                locks.join(", ")
                            ),
                        });
                    }
                }
                canonicalize_lock_order(target, names, body, local_types, changes);
            }
            _ => {}
        }
    }
}

/// Copies a pre-yield `assume x.state ...` into a later `tx` that mutates `x`, so the
/// condition is re-checked under the lock. An assume stops being copied once `x.state`
/// (or the binding `x`) is written, because it no longer describes `x` at that point.
fn recheck_assumes_under_lock(target: &str, stmts: &mut [Stmt], changes: &mut Vec<OptChange>) {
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
            StmtKind::Tx { body, label, .. } if seen_yield && !pre_yield_assumes.is_empty() => {
                let mut already_checked: Vec<String> = Vec::new();
                for inner in body.iter() {
                    if let StmtKind::Assume { cond } = &inner.kind {
                        collect_state_vars(cond, &mut already_checked);
                    }
                }
                let mut to_insert: Vec<Stmt> = Vec::new();
                for inner in body.iter() {
                    let mutated_var = match &inner.kind {
                        StmtKind::Assign { target_name, .. } => target_name.as_str(),
                        StmtKind::Delete { target_name, by_key: None } => target_name.as_str(),
                        _ => continue,
                    };
                    if already_checked.iter().any(|v| v == mutated_var) {
                        continue;
                    }
                    let Some((_, cond_expr, cloc)) = pre_yield_assumes.iter().find(|(v, _, _)| v == mutated_var) else {
                        continue;
                    };
                    already_checked.push(mutated_var.to_string());
                    to_insert.push(Stmt {
                        loc: *cloc,
                        kind: StmtKind::Assume { cond: cond_expr.clone() },
                    });
                    changes.push(OptChange {
                        pass: "RECHECK_UNDER_LOCK".to_string(),
                        target: target.to_string(),
                        description: format!(
                            "Inserted post-yield `assume` re-check on '{}' inside `tx` '{}' to prevent TOCTOU race",
                            mutated_var,
                            label.as_deref().unwrap_or("tx")
                        ),
                    });
                }
                if !to_insert.is_empty() {
                    to_insert.append(body);
                    *body = to_insert;
                }
            }
            _ => {}
        }
        let mut rewritten = HashSet::new();
        collect_state_rewrites(st, &mut rewritten);
        pre_yield_assumes.retain(|(v, _, _)| !rewritten.contains(v));
        if stmt_contains_call(st) {
            seen_yield = true;
        }
    }
}

/// Variables whose `.state` is assigned, that are deleted, or that are rebound, anywhere in `st`.
fn collect_state_rewrites(st: &Stmt, out: &mut HashSet<String>) {
    match &st.kind {
        StmtKind::Assign { target_name, field_name, .. } if field_name == "state" => {
            out.insert(target_name.clone());
        }
        StmtKind::Delete { target_name, by_key: None } => {
            out.insert(target_name.clone());
        }
        StmtKind::LetCall { var_name, .. } => {
            out.insert(var_name.clone());
        }
        StmtKind::Create { var_name: Some(v), .. }
        | StmtKind::Upsert { var_name: Some(v), .. }
        | StmtKind::Query { var_name: Some(v), .. } => {
            out.insert(v.clone());
        }
        StmtKind::If { then_body, else_body, .. } => {
            for s in then_body.iter().chain(else_body) {
                collect_state_rewrites(s, out);
            }
        }
        StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => {
            for s in body {
                collect_state_rewrites(s, out);
            }
        }
        _ => {}
    }
}

/// True if `st` performs a call (a yield point), at any nesting depth.
fn stmt_contains_call(st: &Stmt) -> bool {
    match &st.kind {
        StmtKind::Call { .. } | StmtKind::LetCall { .. } => true,
        StmtKind::If { then_body, else_body, .. } => then_body.iter().chain(else_body).any(stmt_contains_call),
        StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => body.iter().any(stmt_contains_call),
        _ => false,
    }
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
        StmtKind::ForQuery { filter_values, body, .. } => {
            collect_filter_vars(filter_values, out);
            for s in body {
                collect_used_vars(s, out);
            }
        }
        // A query's filter values can read earlier bindings (`by(src == a.k)`).
        StmtKind::Query { filter_values, .. } => collect_filter_vars(filter_values, out),
    }
}

fn collect_filter_vars(filter_values: &[Option<Expr>], out: &mut HashSet<String>) {
    for value in filter_values.iter().flatten() {
        collect_expr_vars(value, out);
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser;

    /// Two systems so that `Ledger.Post` is a cross-system call from `Payments`.
    const PRELUDE: &str = r#"
subsystem Payments
layer test
group InternalSystem
system Ledger in InternalSystem
system Payments in InternalSystem
resource Account {
    states { Active, Frozen }
    initial Active
    balance : int
}
resource Transfer {
    states { Pending, Done }
    initial Pending
}
system Ledger
action Ledger.Post(acc: Account, amount: int) -> int {
    on Ok
}
action Ledger.FindAccount(amount: int) -> Account {
    on Ok
}
system Payments
"#;

    /// Optimizes `action X(acc: Account, t: Transfer, amount: int) { on Ok { <flow> } }`.
    fn optimize_flow(flow: &str) -> (Vec<Stmt>, Vec<OptChange>) {
        let src = format!(
            "{}\naction X(acc: Account, t: Transfer, amount: int) {{\n    on Ok {{\n{}\n    }}\n}}\n",
            PRELUDE, flow
        );
        let mut spec = Spec::default();
        parser::parse_into_spec("test.bspec", &src, &mut spec).expect("test spec parses");
        let changes = optimize_spec(&mut spec);
        let action = spec.actions.iter().find(|a| a.name == "X").unwrap();
        (action.branches[0].body.clone(), changes)
    }

    fn count_pass(changes: &[OptChange], pass: &str) -> usize {
        changes.iter().filter(|c| c.pass == pass).count()
    }

    fn tx_body(st: &Stmt) -> &[Stmt] {
        match &st.kind {
            StmtKind::Tx { body, .. } => body,
            other => panic!("expected tx, got {:?}", other),
        }
    }

    #[test]
    fn hoist_keeps_call_whose_result_is_used_later_in_tx() {
        let (body, changes) = optimize_flow(
            "tx \"T\" locks(acc) {\n acc.balance = acc.balance - amount\n let r = call Ledger.Post(acc, amount)\n acc.balance = r\n }",
        );
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 0);
        assert_eq!(body.len(), 1);
        assert!(matches!(tx_body(&body[0])[1].kind, StmtKind::LetCall { .. }));
    }

    #[test]
    fn hoist_moves_only_leading_and_trailing_calls() {
        let (body, changes) = optimize_flow(
            "tx \"T\" locks(acc) {\n call Ledger.Post(acc, amount)\n acc.balance = 1\n let r = call Ledger.Post(acc, amount)\n }\n acc.balance = r",
        );
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 2);
        assert!(matches!(body[0].kind, StmtKind::Call { .. }));
        assert_eq!(tx_body(&body[1]).len(), 1);
        assert!(matches!(body[2].kind, StmtKind::LetCall { .. }));
        assert!(matches!(body[3].kind, StmtKind::Assign { .. }));
    }

    #[test]
    fn hoist_keeps_call_reading_locked_row_fields() {
        // Hoisting would read `acc.balance` before `locks(acc)` is acquired.
        let (body, changes) = optimize_flow(
            "tx \"T\" locks(acc) {\n let r = call Ledger.Post(acc, acc.balance)\n acc.balance = acc.balance - r\n }",
        );
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 0);
        assert!(matches!(tx_body(&body[0])[0].kind, StmtKind::LetCall { .. }));
        // Same for a lock on the whole resource type.
        let (_, changes) = optimize_flow(
            "tx \"T\" locks(Account) {\n let r = call Ledger.Post(acc, acc.balance)\n acc.balance = r\n }",
        );
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 0);
    }

    #[test]
    fn dead_query_elimination_counts_uses_in_query_filters() {
        let (body, changes) = optimize_flow(
            "let a = query Account by(balance == amount)\n let b = query Account by(balance == a.balance)\n tx locks(b) {\n b.balance = 1\n }",
        );
        assert_eq!(count_pass(&changes, "DEAD_CODE_ELIMINATION"), 0, "{changes:?}");
        assert!(matches!(&body[0].kind, StmtKind::Query { var_name: Some(v), .. } if v == "a"));
        // Uses in a `for` filter and in a nested block count too.
        let (_, changes) = optimize_flow(
            "let a = query Account by(balance == amount)\n if amount > 0 {\n for t2 in query Transfer by(state == a.balance) {\n }\n }",
        );
        assert_eq!(count_pass(&changes, "DEAD_CODE_ELIMINATION"), 0, "{changes:?}");
    }

    #[test]
    fn recheck_is_not_copied_after_state_was_changed() {
        let (body, changes) = optimize_flow(
            "assume acc.state == Active\n call Ledger.Post(acc, amount)\n tx \"A\" locks(acc) {\n acc.state = Frozen\n }\n call Ledger.Post(acc, amount)\n tx \"B\" locks(acc) {\n acc.balance = 0\n }",
        );
        assert_eq!(count_pass(&changes, "RECHECK_UNDER_LOCK"), 1);
        assert!(matches!(tx_body(&body[2])[0].kind, StmtKind::Assume { .. }));
        assert!(!matches!(tx_body(&body[4])[0].kind, StmtKind::Assume { .. }));
    }

    #[test]
    fn coalesced_tx_keeps_both_labels() {
        let (body, changes) =
            optimize_flow("tx \"A\" locks(acc) {\n acc.balance = 1\n }\n tx \"B\" locks(acc) {\n acc.balance = 2\n }");
        assert_eq!(count_pass(&changes, "COALESCE_ADJACENT_TX"), 1);
        match &body[0].kind {
            StmtKind::Tx { label, .. } => assert_eq!(label.as_deref(), Some("A+B")),
            other => panic!("expected tx, got {:?}", other),
        }
    }

    #[test]
    fn lock_order_sorts_nested_tx_by_resource_type() {
        let (body, changes) = optimize_flow("if amount > 0 {\n tx locks(t, acc) {\n acc.balance = 1\n }\n }");
        assert_eq!(count_pass(&changes, "CANONICALIZE_LOCK_ORDER"), 1);
        let StmtKind::If { then_body, .. } = &body[0].kind else {
            panic!("expected if")
        };
        match &then_body[0].kind {
            StmtKind::Tx { locks, .. } => assert_eq!(locks, &["acc".to_string(), "t".to_string()]),
            other => panic!("expected tx, got {:?}", other),
        }
    }

    #[test]
    fn lock_order_keeps_same_type_locks_in_place() {
        let (_, changes) = optimize_flow("let b = query Account\n tx locks(b, acc) {\n acc.balance = b.balance\n }");
        assert_eq!(count_pass(&changes, "CANONICALIZE_LOCK_ORDER"), 0);
    }

    #[test]
    fn lock_order_uses_return_type_of_call_bindings() {
        // `b` is an Account: sorted by type it goes before Transfer `t` (by name it would not).
        let (body, changes) =
            optimize_flow("let b = call Ledger.FindAccount(amount)\n tx locks(t, b) {\n b.balance = 1\n }");
        assert_eq!(count_pass(&changes, "CANONICALIZE_LOCK_ORDER"), 1);
        match &body[1].kind {
            StmtKind::Tx { locks, .. } => assert_eq!(locks, &["b".to_string(), "t".to_string()]),
            other => panic!("expected tx, got {:?}", other),
        }
    }

    #[test]
    fn lock_order_bindings_do_not_leak_out_of_if_and_for_bodies() {
        // Inside the `for`, `acc` is a Transfer; after it, `acc` is the Account parameter again,
        // so `locks(t, acc)` must be reordered to Account-before-Transfer.
        for flow in [
            "if amount > 0 {\n for acc in query Transfer {\n }\n }\n tx locks(t, acc) {\n t.state = Done\n }",
            "if amount > 0 {\n let acc = query Transfer\n }\n tx locks(t, acc) {\n t.state = Done\n }",
        ] {
            let (body, changes) = optimize_flow(flow);
            assert_eq!(count_pass(&changes, "CANONICALIZE_LOCK_ORDER"), 1, "{flow}");
            match &body[1].kind {
                StmtKind::Tx { locks, .. } => assert_eq!(locks, &["acc".to_string(), "t".to_string()]),
                other => panic!("expected tx, got {:?}", other),
            }
        }
    }

    #[test]
    fn introduced_findings_compare_kind_and_subject() {
        let finding = |kind: &str, subject: &str| VerifyFinding {
            kind: kind.to_string(),
            subject: subject.to_string(),
            branch: None,
            rule: None,
            loc: crate::ast::SrcLoc { line: 0, col: 0, file: 0 },
            message: String::new(),
            counterexample_json: None,
        };
        let before = vec![finding("CROSS_SYSTEM_TX", "X")];
        let after = vec![finding("CROSS_SYSTEM_TX", "X"), finding("CROSS_SYSTEM_TX", "Y")];
        let introduced = findings_introduced(&before, &after);
        assert_eq!(introduced.len(), 1);
        assert_eq!(introduced[0].subject, "Y");
    }
}
