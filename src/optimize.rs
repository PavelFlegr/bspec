use std::collections::{HashMap, HashSet};

use crate::ast::*;
use crate::verify::VerifyFinding;

mod call_effects;
mod effect_trace;

use call_effects::{ActionResolver, CallAccess, CallSummary, DELETED};

#[derive(Debug, Clone)]
pub struct OptChange {
    pub pass: String,
    pub target: String,
    pub description: String,
}

pub(super) fn branch_label(br: &Branch) -> String {
    match &br.subcode {
        Some(sub) => format!("on {}(\"{}\")", br.category.as_str(), sub),
        None => format!("on {}", br.category.as_str()),
    }
}

/// Runs the flow & schema rewrites on a `Spec`. Returns the ordered list of transformations applied.
///
/// Works on both resolved single-view specs (`bspec-rs optimize`) and unresolved multi-layer
/// specs (`web/optimization.rs`).
///
/// The rewrites are heuristics: callers must re-run resolve + sema + verify on the result and
/// reject it when `findings_introduced` reports anything (see `main.rs` and `web.rs`).
pub fn optimize_spec(spec: &mut Spec) -> Vec<OptChange> {
    let mut changes = Vec::new();

    let spec_names = SpecNames::of(spec);

    // 1. Optimize every action branch flow
    for (aidx, act) in spec.actions.iter_mut().enumerate() {
        let owner_sys = spec_names.resolver.action_owners[aidx].as_deref();
        let act_name = act.name.clone();
        let param_types = resource_typed_params(&act.params);
        for br in &mut act.branches {
            if br.body.is_empty() {
                continue;
            }
            let target = format!("{} :: {}", act_name, branch_label(br));
            optimize_stmt_block(
                &target,
                br.layer_idx,
                owner_sys,
                &spec_names,
                &param_types,
                &[],
                &mut br.body,
                &mut changes,
            );
            canonicalize_lock_order(
                &target,
                br.layer_idx,
                owner_sys,
                &spec_names,
                &mut br.body,
                &mut param_types.clone(),
                &mut changes,
            );
        }
    }

    // 1b. Optimize every `refine action` branch flow (present in unresolved multi-layer specs)
    let action_params: Vec<RowTypes> = spec.actions.iter().map(|a| resource_typed_params(&a.params)).collect();
    for ra in &mut spec.refine_actions {
        let target_idx = spec_names.resolver.resolve_action(ra.layer_idx, None, &ra.name);
        let owner_sys_owned = target_idx
            .and_then(|i| spec_names.resolver.action_owners[i].clone())
            .or_else(|| ra.name.split_once('.').map(|(s, _)| s.to_string()));
        let owner_sys = owner_sys_owned.as_deref();
        let empty_params = RowTypes::new();
        let param_types = target_idx.map_or(&empty_params, |i| &action_params[i]);
        let ra_name = ra.name.clone();
        for br in &mut ra.branches {
            if br.body.is_empty() {
                continue;
            }
            let target = format!("{} :: {}", ra_name, branch_label(br));
            optimize_stmt_block(
                &target,
                br.layer_idx,
                owner_sys,
                &spec_names,
                param_types,
                &[],
                &mut br.body,
                &mut changes,
            );
            canonicalize_lock_order(
                &target,
                br.layer_idx,
                owner_sys,
                &spec_names,
                &mut br.body,
                &mut param_types.clone(),
                &mut changes,
            );
        }
    }

    // 2. Optimize every event handler flow
    let resources = spec.resources.clone();
    let refine_resources = spec.refine_resources.clone();
    for ev in &mut spec.events {
        let owner_sys_owned = call_effects::owner_system_name(&ev.name, ev.system_idx, &spec.systems);
        let owner_sys = owner_sys_owned.as_deref();
        let ev_name = ev.name.clone();
        let param_types = resource_typed_params(&ev.params);
        for hidx in 0..ev.handlers.len() {
            if ev.handlers[hidx].body.is_empty() {
                continue;
            }
            let dispatch: Vec<Stmt> = dispatch_check_parts(&resources, &refine_resources, ev, &ev.handlers[hidx])
                .into_iter()
                .collect();
            let h = &mut ev.handlers[hidx];
            let target = format!("{} :: on {}", ev_name, h.state_name);
            optimize_stmt_block(
                &target,
                ev.layer_idx,
                owner_sys,
                &spec_names,
                &param_types,
                &dispatch,
                &mut h.body,
                &mut changes,
            );
            canonicalize_lock_order(
                &target,
                ev.layer_idx,
                owner_sys,
                &spec_names,
                &mut h.body,
                &mut param_types.clone(),
                &mut changes,
            );
        }
    }

    // 3. Optimize indexes: synthesize missing B-tree indexes for unindexed/partial queries
    //    and prune strictly redundant non-unique prefix indexes.
    optimize_indexes(spec, &spec_names.resolver, &mut changes);

    changes
}

pub(super) fn dispatch_check(spec: &Spec, ev: &EventDecl, handler: &EventHandler) -> Option<Stmt> {
    dispatch_check_parts(&spec.resources, &spec.refine_resources, ev, handler)
}

/// The condition event dispatch establishes before a handler runs: `assume <primary
/// row>.state == <handled state>`, located at the handler. `None` when the handler also
/// receives child states a refinement maps to its state (the condition would be too strong)
/// or the event has no row parameter.
fn dispatch_check_parts(
    resources: &[ResourceDecl],
    refine_resources: &[RefineResourceDecl],
    ev: &EventDecl,
    handler: &EventHandler,
) -> Option<Stmt> {
    let (row, res_name) = ev.params.iter().find_map(|p| Some((&p.name, call_effects::row_type_of(&p.ty)?)))?;
    let ridx = resources.iter().position(|r| r.name == res_name)?;
    let res = &resources[ridx];
    let sidx = res.states.iter().position(|s| *s == handler.state_name)?;
    let maps_to_handled = |mut st: usize| {
        // Bounded walk: a malformed map must not loop forever.
        for _ in 0..res.states.len() {
            match res.state_parent_map.get(st).copied().flatten() {
                Some(parent) if parent == sidx => return true,
                Some(parent) => st = parent,
                None => return false,
            }
        }
        false
    };
    if (0..res.states.len()).any(|st| st != sidx && maps_to_handled(st)) {
        return None;
    }
    // In an unresolved multi-layer spec, check `refine_resources` for child states mapped
    // (directly or transitively) to `handler.state_name`.
    if !refine_resources.is_empty() {
        let mut mapped_targets: HashSet<&str> = HashSet::from([handler.state_name.as_str()]);
        loop {
            let before_len = mapped_targets.len();
            for rr in refine_resources.iter().filter(|rr| rr.name == res_name) {
                for m in &rr.state_maps {
                    if mapped_targets.contains(m.parent_state.as_str()) {
                        mapped_targets.insert(m.child_state.as_str());
                    }
                }
            }
            if mapped_targets.len() == before_len {
                break;
            }
        }
        if mapped_targets.len() > 1 {
            return None;
        }
    }
    let expr = |kind: ExprKind, ty: ValueType| Expr { loc: handler.loc, kind, ty, origin_layer: ev.layer_idx };
    let ident = |name: &str, state: Option<usize>| ExprKind::Ident {
        name: name.to_string(),
        state_res_idx: state.map(|_| ridx),
        state_val_idx: state,
        system_idx: None,
    };
    let row_state = ExprKind::Field {
        target: Box::new(expr(ident(row, None), ValueType::Resource { name: res_name.clone(), res_idx: Some(ridx) })),
        field: "state".to_string(),
        res_idx: Some(ridx),
        field_idx: None,
    };
    let cond = ExprKind::Binary {
        op: BinaryOp::Eq,
        lhs: Box::new(expr(row_state, ValueType::State { res_idx: ridx })),
        rhs: Box::new(expr(ident(&handler.state_name, Some(sidx)), ValueType::State { res_idx: ridx })),
    };
    Some(Stmt { loc: handler.loc, kind: StmtKind::Assume { cond: expr(cond, ValueType::Bool) } })
}

/// Findings present after an optimization that were not present before it. Findings are
/// compared as a multiset keyed by kind, flow (action or event), branch or handler, rule, and
/// what the finding is about: its message (which names the rows, fields, calls and rules
/// involved), but not its location, since rewrites move lines. A rewrite that fixes one finding
/// and introduces another of the same kind in the same branch (another row, another field) is
/// therefore rejected, and so is a second finding of a kind where one already existed.
/// A non-empty result means the rewrite must be rejected.
pub fn findings_introduced<'a>(before: &[VerifyFinding], after: &'a [VerifyFinding]) -> Vec<&'a VerifyFinding> {
    let key = |f: &VerifyFinding| (f.kind.clone(), f.subject.clone(), f.branch.clone(), f.rule.clone());
    let mut unmatched_before: HashMap<_, Vec<&str>> = HashMap::new();
    for f in before {
        unmatched_before.entry(key(f)).or_default().push(&f.message);
    }
    after
        .iter()
        .filter(|a| {
            let Some(messages) = unmatched_before.get_mut(&key(a)) else { return true };
            // Prefer an identical message, so a renamed transaction does not take another
            // finding's counterpart.
            let counterpart = messages
                .iter()
                .position(|m| *m == a.message)
                .or_else(|| messages.iter().position(|m| same_finding_message(m, &a.message)));
            match counterpart {
                Some(i) => {
                    messages.swap_remove(i);
                    false
                }
                None => true,
            }
        })
        .collect()
}

/// Do two finding messages describe the same thing? They must be equal except that a quoted
/// name may have become a merged transaction label that contains it (`'T'` -> `'T+U'`: the
/// coalescing pass merges adjacent `tx` blocks and joins their labels).
fn same_finding_message(before: &str, after: &str) -> bool {
    let (before_parts, after_parts): (Vec<&str>, Vec<&str>) = (before.split('\'').collect(), after.split('\'').collect());
    before_parts.len() == after_parts.len()
        && before_parts.iter().zip(&after_parts).enumerate().all(|(i, (b, a))| {
            // Odd parts are the quoted ones.
            b == a || (i % 2 == 1 && a.split('+').any(|label| label == *b))
        })
}

/// Explains every flow of `optimized` (the result of `optimize_spec` on a copy of `original`)
/// whose rewrite is not one the passes are allowed to make: an effect (including a header
/// spawn) dropped, reordered or moved to another row, a query that selects other rows, a
/// transaction split or a write moved out of one, a call that lost a lock on a row it touches,
/// a check or query that lost a lock, or an added re-check that this flow itself may have made
/// false. Empty when the rewrite keeps every flow's
/// meaning. Cheap (linear in the flows); a stricter gate than `findings_introduced`, which only
/// sees what the verifier reports.
pub fn rewrite_problems(original: &Spec, optimized: &Spec) -> Vec<String> {
    effect_trace::rewrite_problems(original, optimized)
}

/// Spec-level lookups the flow rewrites need.
pub(super) struct SpecNames {
    pub(super) resolver: ActionResolver,
    /// Declared resource names and the layers they are declared in (`tx locks(Account)`).
    resources_by_name: HashMap<String, Vec<usize>>,
    /// Per `spec.actions` index: the cells a call to it may read and write (transitively).
    calls: Vec<CallSummary>,
}

impl SpecNames {
    pub(super) fn of(spec: &Spec) -> Self {
        let resolver = ActionResolver::of(spec);
        let calls = call_effects::call_summaries(spec, &resolver);
        let mut resources_by_name: HashMap<String, Vec<usize>> = HashMap::new();
        for r in &spec.resources {
            resources_by_name.entry(r.name.clone()).or_default().push(r.layer_idx);
        }
        SpecNames { resolver, resources_by_name, calls }
    }

    /// What a call to `callee` in `(layer_idx, owner_sys)` may read and write, in terms of row types.
    pub(super) fn call_access(&self, layer_idx: usize, owner_sys: Option<&str>, callee: &str) -> CallAccess {
        let callee_idx = self.resolver.resolve_action(layer_idx, owner_sys, callee);
        CallAccess::of(&self.calls, &self.resolver, callee_idx)
    }

    pub(super) fn returned_resource_of(&self, layer_idx: usize, owner_sys: Option<&str>, callee: &str) -> Option<String> {
        let callee_idx = self.resolver.resolve_action(layer_idx, owner_sys, callee)?;
        self.resolver.returned_resource[callee_idx].clone()
    }

    pub(super) fn resource_visible(&self, layer_idx: usize, name: &str) -> bool {
        self.resources_by_name
            .get(name)
            .is_some_and(|layers| layers.iter().any(|&decl_layer| self.resolver.sees(layer_idx, decl_layer)))
    }
}

/// In-scope row variables and their resource type. A name missing from the map is either
/// not a row or of unknown type; passes must treat it conservatively.
type RowTypes = HashMap<String, String>;

/// Rewrites one statement block. `entry_types` are the row variables in scope at its start.
///
/// Every pass keeps the meaning of the flow (which rows are read, written and locked, in which
/// order, and which values every name refers to) except for the deliberate change it names:
/// more atomicity, a call outside a lock, or an extra re-check. Each pass states the
/// preconditions that make this hold; `tests::optimized_flows_keep_their_effects` checks them
/// on every spec in the repository.
///
/// `entry_checks` are `assume`s that hold when the block starts without being part of it (event
/// dispatch on the handler's state): they are re-checked under later locks like the block's own.
#[allow(clippy::too_many_arguments)]
fn optimize_stmt_block(
    target: &str,
    flow_layer: usize,
    owner_sys: Option<&str>,
    names: &SpecNames,
    entry_types: &RowTypes,
    entry_checks: &[Stmt],
    stmts: &mut Vec<Stmt>,
    changes: &mut Vec<OptChange>,
) {
    fold_constant_ifs(target, flow_layer, owner_sys, names, entry_types, stmts, changes);
    hoist_cross_system_calls(target, flow_layer, owner_sys, names, entry_types, stmts, changes);
    absorb_spawns_into_tx(target, stmts, changes);
    coalesce_adjacent_txs(target, stmts, changes);
    recheck_assumes_under_lock(target, flow_layer, owner_sys, names, entry_types, entry_checks, stmts, changes);
}

fn change(pass: &str, target: &str, description: String) -> OptChange {
    OptChange { pass: pass.to_string(), target: target.to_string(), description }
}

/// Pass 1: replaces `if true/false { ... }` by the taken branch, and optimizes nested blocks.
///
/// Precondition: the taken branch binds no name. Spliced into the enclosing block, its `let`s
/// would become visible to later statements and change which row a later name refers to (or
/// clash with a later binding of the same name), so such an `if` is kept as is.
fn fold_constant_ifs(
    target: &str,
    flow_layer: usize,
    owner_sys: Option<&str>,
    names: &SpecNames,
    entry_types: &RowTypes,
    stmts: &mut Vec<Stmt>,
    changes: &mut Vec<OptChange>,
) {
    let mut types = entry_types.clone();
    let mut folded = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        let mut produced = match st.kind {
            StmtKind::If { cond, mut then_body, mut else_body } => {
                let constant = match cond.kind {
                    ExprKind::BoolLit(b) => Some(b),
                    _ => None,
                };
                match constant {
                    Some(b) if block_bindings(if b { &then_body } else { &else_body }).is_empty() => {
                        changes.push(change(
                            "DEAD_CODE_ELIMINATION",
                            target,
                            format!("Folded constant `if {}` branch", b),
                        ));
                        let mut chosen = if b { then_body } else { else_body };
                        optimize_stmt_block(target, flow_layer, owner_sys, names, &types, &[], &mut chosen, changes);
                        chosen
                    }
                    _ => {
                        optimize_stmt_block(target, flow_layer, owner_sys, names, &types, &[], &mut then_body, changes);
                        optimize_stmt_block(target, flow_layer, owner_sys, names, &types, &[], &mut else_body, changes);
                        vec![Stmt { loc: st.loc, kind: StmtKind::If { cond, then_body, else_body } }]
                    }
                }
            }
            StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, mut body } => {
                let mut body_types = types.clone();
                body_types.insert(var_name.clone(), res_name.clone());
                optimize_stmt_block(target, flow_layer, owner_sys, names, &body_types, &[], &mut body, changes);
                vec![Stmt {
                    loc: st.loc,
                    kind: StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body },
                }]
            }
            StmtKind::Tx { label, locks, mut body } => {
                // Inside a `tx`, fold constant `if`s (and recurse into nested blocks inside the `tx`)
                // without applying top-level transaction-boundary rewrites.
                fold_tx_body_constant_ifs(target, flow_layer, owner_sys, names, &types, &mut body, changes);
                vec![Stmt { loc: st.loc, kind: StmtKind::Tx { label, locks, body } }]
            }
            other => vec![Stmt { loc: st.loc, kind: other }],
        };
        for st in &produced {
            bind_row_types(st, flow_layer, owner_sys, names, &mut types);
        }
        folded.append(&mut produced);
    }
    *stmts = folded;
}

/// Folds constant `if`s inside a `tx` body without running top-level out-of-tx passes
/// (`hoist_cross_system_calls`, `absorb_spawns_into_tx`, `recheck_assumes_under_lock`) that
/// assume statements sit outside any enclosing transaction.
fn fold_tx_body_constant_ifs(
    target: &str,
    flow_layer: usize,
    owner_sys: Option<&str>,
    names: &SpecNames,
    entry_types: &RowTypes,
    stmts: &mut Vec<Stmt>,
    changes: &mut Vec<OptChange>,
) {
    let mut types = entry_types.clone();
    let mut folded = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        let mut produced = match st.kind {
            StmtKind::If { cond, mut then_body, mut else_body } => {
                let constant = match cond.kind {
                    ExprKind::BoolLit(b) => Some(b),
                    _ => None,
                };
                match constant {
                    Some(b) if block_bindings(if b { &then_body } else { &else_body }).is_empty() => {
                        changes.push(change(
                            "DEAD_CODE_ELIMINATION",
                            target,
                            format!("Folded constant `if {}` branch", b),
                        ));
                        let mut chosen = if b { then_body } else { else_body };
                        fold_tx_body_constant_ifs(target, flow_layer, owner_sys, names, &types, &mut chosen, changes);
                        chosen
                    }
                    _ => {
                        fold_tx_body_constant_ifs(target, flow_layer, owner_sys, names, &types, &mut then_body, changes);
                        fold_tx_body_constant_ifs(target, flow_layer, owner_sys, names, &types, &mut else_body, changes);
                        vec![Stmt { loc: st.loc, kind: StmtKind::If { cond, then_body, else_body } }]
                    }
                }
            }
            StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, mut body } => {
                let mut body_types = types.clone();
                body_types.insert(var_name.clone(), res_name.clone());
                fold_tx_body_constant_ifs(target, flow_layer, owner_sys, names, &body_types, &mut body, changes);
                vec![Stmt {
                    loc: st.loc,
                    kind: StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body },
                }]
            }
            StmtKind::Tx { label, locks, mut body } => {
                fold_tx_body_constant_ifs(target, flow_layer, owner_sys, names, &types, &mut body, changes);
                vec![Stmt { loc: st.loc, kind: StmtKind::Tx { label, locks, body } }]
            }
            other => vec![Stmt { loc: st.loc, kind: other }],
        };
        for st in &produced {
            bind_row_types(st, flow_layer, owner_sys, names, &mut types);
        }
        folded.append(&mut produced);
    }
    *stmts = folded;
}

/// Pass 2: hoists cross-system calls out of `tx` blocks (eliminates CROSS_SYSTEM_TX).
///
/// Preconditions, per moved call:
/// - it is at the very start or very end of the tx, so no other statement is reordered
///   relative to it and every call result is still defined before its uses;
/// - its result binding is not a lock variable (`tx locks(acc) { let acc = call ... }`):
///   moved before the tx, it would change which row the tx locks;
/// - its arguments read no field of a row that may be locked by the tx. Moved out, the read
///   would happen without the lock. Any row whose type matches a locked row's type may alias
///   it, so only reads of rows of other (known) types are safe;
/// - the callee (transitively) reads or writes no field of a row that may be locked by the tx
///   (`let nb = call Recompute(a); a.balance = nb` under `locks(a)`): moved out, the callee
///   would see or change the row while another flow can update it, and the write after it
///   would be a lost update.
fn hoist_cross_system_calls(
    target: &str,
    flow_layer: usize,
    owner_sys: Option<&str>,
    names: &SpecNames,
    entry_types: &RowTypes,
    stmts: &mut Vec<Stmt>,
    changes: &mut Vec<OptChange>,
) {
    let mut types = entry_types.clone();
    let mut hoisted = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        let StmtKind::Tx { label, locks, mut body } = st.kind else {
            bind_row_types(&st, flow_layer, owner_sys, names, &mut types);
            hoisted.push(st);
            continue;
        };
        let locked = LockedTypes::of(&locks, &types, flow_layer, names);
        let mut types_in_body = types.clone();
        let movable: Vec<bool> = body
            .iter()
            .map(|s| {
                let ok = is_cross_system_call(s, flow_layer, owner_sys, names)
                    && !binds_lock_variable(s, &locks)
                    && !call_reads_possibly_locked_fields(s, &locked, &types_in_body)
                    && !names
                        .call_access(flow_layer, owner_sys, callee_of(s))
                        .touches_any_of(&|ty| locked.may_cover(ty));
                bind_row_types(s, flow_layer, owner_sys, names, &mut types_in_body);
                ok
            })
            .collect();
        let leading = movable.iter().take_while(|&&m| m).count();
        let trailing = movable[leading..].iter().rev().take_while(|&&m| m).count();
        let after: Vec<Stmt> = body.split_off(body.len() - trailing);
        let before: Vec<Stmt> = body.drain(..leading).collect();
        for (moved, place) in before.iter().map(|s| (s, "before")).chain(after.iter().map(|s| (s, "after"))) {
            changes.push(change(
                "HOIST_CROSS_SYSTEM_CALL",
                target,
                format!("Hoisted cross-system call '{}' {} `tx`", callee_of(moved), place),
            ));
        }
        hoisted.extend(before);
        if !body.is_empty() {
            hoisted.push(Stmt { loc: st.loc, kind: StmtKind::Tx { label, locks, body } });
        } else {
            changes.push(change("DEAD_CODE_ELIMINATION", target, "Removed empty `tx` block after hoisting".to_string()));
        }
        hoisted.extend(after);
        types = types_in_body;
    }
    *stmts = hoisted;
}

/// Pass 3: moves a `spawn` that directly follows a mutating `tx` into it (transactional
/// outbox). The spawn stays in the same position relative to every other statement.
fn absorb_spawns_into_tx(target: &str, stmts: &mut Vec<Stmt>, changes: &mut Vec<OptChange>) {
    let mut outboxed: Vec<Stmt> = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        if let (StmtKind::Spawn { event_name, .. }, Some(prev)) = (&st.kind, outboxed.last_mut()) {
            if let StmtKind::Tx { body, label, .. } = &mut prev.kind {
                if block_has_mutation(body) {
                    changes.push(change(
                        "OUTBOX_ABSORB_SPAWN",
                        target,
                        format!(
                            "Moved `spawn {}` inside preceding `tx` '{}' (transactional outbox)",
                            event_name,
                            label.as_deref().unwrap_or("tx")
                        ),
                    ));
                    body.push(st);
                    continue;
                }
            }
        }
        outboxed.push(st);
    }
    *stmts = outboxed;
}

/// Pass 4: merges adjacent `tx` blocks into one atomic `tx` (fewer round-trips, no split-tx
/// hazard).
///
/// Precondition: no lock of the second tx names a variable bound inside the first. Its locks
/// would move above that binding and lock a different row (the earlier binding of that name)
/// or an undefined one. With that excluded, equal lock names in both txs denote the same row,
/// so deduplicating them by name is exact.
fn coalesce_adjacent_txs(target: &str, stmts: &mut Vec<Stmt>, changes: &mut Vec<OptChange>) {
    let mut coalesced: Vec<Stmt> = Vec::with_capacity(stmts.len());
    for st in stmts.drain(..) {
        if let (StmtKind::Tx { locks: second_locks, .. }, Some(prev)) = (&st.kind, coalesced.last()) {
            if let StmtKind::Tx { body: first_body, .. } = &prev.kind {
                let bound_in_first = block_bindings(first_body);
                if second_locks.iter().any(|l| bound_in_first.contains(l)) {
                    coalesced.push(st);
                    continue;
                }
                let StmtKind::Tx { label: label2, locks: locks2, body: body2 } = st.kind else { unreachable!() };
                let Some(Stmt { kind: StmtKind::Tx { label: label1, locks: locks1, body: body1 }, .. }) = coalesced.last_mut()
                else {
                    unreachable!()
                };
                changes.push(change(
                    "COALESCE_ADJACENT_TX",
                    target,
                    format!(
                        "Coalesced adjacent transactions '{}' and '{}' into one atomic `tx`",
                        label1.as_deref().unwrap_or("tx"),
                        label2.as_deref().unwrap_or("tx")
                    ),
                ));
                *label1 = combine_tx_labels(label1.take(), label2);
                for lock in locks2 {
                    if !locks1.contains(&lock) {
                        locks1.push(lock);
                    }
                }
                body1.extend(body2);
                continue;
            }
        }
        coalesced.push(st);
    }
    *stmts = coalesced;
}

/// Names a statement binds in the enclosing scope: its own `let`, plus those of a `tx` body
/// (a `tx` is not a lexical scope; `if` and `for` bodies are).
fn stmt_bindings(st: &Stmt, out: &mut Vec<String>) {
    match &st.kind {
        StmtKind::LetCall { var_name, .. } => out.push(var_name.clone()),
        StmtKind::Create { var_name: Some(v), .. }
        | StmtKind::Upsert { var_name: Some(v), .. }
        | StmtKind::Query { var_name: Some(v), .. } => out.push(v.clone()),
        StmtKind::Tx { body, .. } => body.iter().for_each(|s| stmt_bindings(s, out)),
        _ => {}
    }
}

/// Names a block binds that stay visible after it (if spliced into the enclosing block).
fn block_bindings(stmts: &[Stmt]) -> Vec<String> {
    let mut out = Vec::new();
    stmts.iter().for_each(|s| stmt_bindings(s, &mut out));
    out
}

/// Updates `types` with the row bindings `st` makes visible after it.
fn bind_row_types(st: &Stmt, flow_layer: usize, owner_sys: Option<&str>, names: &SpecNames, types: &mut RowTypes) {
    match &st.kind {
        StmtKind::Create { var_name: Some(v), res_name, .. }
        | StmtKind::Upsert { var_name: Some(v), res_name, .. }
        | StmtKind::Query { var_name: Some(v), res_name, .. } => {
            types.insert(v.clone(), res_name.clone());
        }
        StmtKind::LetCall { var_name, callee, .. } => match names.returned_resource_of(flow_layer, owner_sys, callee) {
            Some(res_name) => {
                types.insert(var_name.clone(), res_name);
            }
            // Rebinding to a non-resource value shadows any earlier row variable.
            None => {
                types.remove(var_name);
            }
        },
        StmtKind::Tx { body, .. } => body.iter().for_each(|s| bind_row_types(s, flow_layer, owner_sys, names, types)),
        _ => {}
    }
}

/// Resource types a `tx locks(...)` list may cover.
enum LockedTypes {
    Known(HashSet<String>),
    /// Some lock is of unknown type: every row may be locked.
    Unknown,
}

impl LockedTypes {
    /// A lock is a row variable (its type) or a resource name (the whole table).
    fn of(locks: &[String], types: &RowTypes, flow_layer: usize, names: &SpecNames) -> Self {
        let mut known = HashSet::new();
        for lock in locks {
            match types.get(lock) {
                Some(ty) => known.insert(ty.clone()),
                None if names.resource_visible(flow_layer, lock) => known.insert(lock.clone()),
                None => return LockedTypes::Unknown,
            };
        }
        LockedTypes::Known(known)
    }

    fn may_cover(&self, row_type: Option<&String>) -> bool {
        match (self, row_type) {
            (LockedTypes::Known(set), Some(ty)) => set.contains(ty),
            _ => true,
        }
    }
}

/// True for `let <lock variable> = call ...`.
fn binds_lock_variable(st: &Stmt, locks: &[String]) -> bool {
    matches!(&st.kind, StmtKind::LetCall { var_name, .. } if locks.contains(var_name))
}

fn is_cross_system_call(st: &Stmt, flow_layer: usize, owner_sys: Option<&str>, names: &SpecNames) -> bool {
    let callee = match &st.kind {
        StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => callee,
        _ => return false,
    };
    let Some(callee_idx) = names.resolver.resolve_action(flow_layer, owner_sys, callee) else {
        return false;
    };
    let callee_sys = names.resolver.action_owners[callee_idx].as_deref();
    owner_sys.is_some() && callee_sys.is_some() && owner_sys != callee_sys
}

/// True if a call argument reads a field (`b.balance`, `b.state`) of a row that may be one of
/// the locked rows: a row of a locked type (it may alias a locked row) or of unknown type.
/// Passing a row itself (its identity) or other values does not read locked data.
fn call_reads_possibly_locked_fields(st: &Stmt, locked: &LockedTypes, types: &RowTypes) -> bool {
    let args = match &st.kind {
        StmtKind::Call { args, .. } | StmtKind::LetCall { args, .. } => args,
        _ => return false,
    };
    args.iter().any(|arg| expr_reads_field_of(arg, &|row| locked.may_cover(row.and_then(|r| types.get(r)))))
}

/// True if `e` reads a field of a row for which `is_locked` holds. The row is given by its
/// variable name, or `None` for a computed row (`a.link.balance`).
fn expr_reads_field_of(e: &Expr, is_locked: &dyn Fn(Option<&str>) -> bool) -> bool {
    let reads = |e: &Expr| expr_reads_field_of(e, is_locked);
    match &e.kind {
        ExprKind::Field { target, .. } => {
            let row = match &target.kind {
                ExprKind::Ident { name, .. } => Some(name.as_str()),
                _ => None,
            };
            is_locked(row) || reads(target)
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
            ValueType::Resource { name, .. } => Some((p.name.clone(), name.clone())),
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
    flow_layer: usize,
    owner_sys: Option<&str>,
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
            StmtKind::LetCall { var_name, callee, .. } => {
                match names.returned_resource_of(flow_layer, owner_sys, callee) {
                    Some(res_name) => {
                        local_types.insert(var_name.clone(), res_name);
                    }
                    // Rebinding to a non-resource value shadows any earlier row variable.
                    None => {
                        local_types.remove(var_name);
                    }
                }
            }
            StmtKind::ForQuery { var_name, res_name, body, .. } => {
                let mut body_types = local_types.clone();
                body_types.insert(var_name.clone(), res_name.clone());
                canonicalize_lock_order(target, flow_layer, owner_sys, names, body, &mut body_types, changes);
            }
            StmtKind::If { then_body, else_body, .. } => {
                canonicalize_lock_order(target, flow_layer, owner_sys, names, then_body, &mut local_types.clone(), changes);
                canonicalize_lock_order(target, flow_layer, owner_sys, names, else_body, &mut local_types.clone(), changes);
            }
            StmtKind::Tx { locks, label, body } => {
                if locks.len() > 1 {
                    let before = locks.clone();
                    // Remove duplicate lock names (including non-adjacent ones) keeping first position,
                    // then stably sort by resource type so distinct same-type variables keep their order.
                    let mut seen = HashSet::new();
                    locks.retain(|l| seen.insert(l.clone()));
                    let lock_type = |lock: &String| local_types.get(lock).cloned().unwrap_or_else(|| lock.clone());
                    locks.sort_by_key(lock_type);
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
                canonicalize_lock_order(target, flow_layer, owner_sys, names, body, local_types, changes);
            }
            _ => {}
        }
    }
}

/// One top-level conjunct of a pre-yield `assume` that reads some row's `.state`, and the
/// names it depends on.
struct PendingRecheck {
    conjunct: Expr,
    loc: SrcLoc,
    /// Row variables whose fields it reads (`acc` in `acc.state`).
    rows: Vec<String>,
    /// Every identifier it mentions (rows, parameters, state names).
    idents: HashSet<String>,
    /// `(row type, field)` it reads; the type is `None` if unknown.
    reads: Vec<(Option<String>, String)>,
}

impl PendingRecheck {
    /// `None` when the conjunct is not about a row's state, or reads a computed row
    /// (`a.link.state`) whose identity this pass cannot track.
    fn new(conjunct: &Expr, loc: SrcLoc, types: &RowTypes) -> Option<Self> {
        let mut state_rows = Vec::new();
        collect_state_vars(conjunct, &mut state_rows);
        let mut reads = Vec::new();
        if state_rows.is_empty() || !collect_field_reads(conjunct, &mut reads) {
            return None;
        }
        let mut idents = HashSet::new();
        collect_expr_vars(conjunct, &mut idents);
        let mut rows: Vec<String> = reads.iter().map(|(row, _)| row.clone()).collect();
        rows.dedup();
        let reads = reads.into_iter().map(|(row, field)| (types.get(&row).cloned(), field)).collect();
        Some(Self { conjunct: conjunct.clone(), loc, rows, idents, reads })
    }

    /// Still true after `effects` unless they rebind a name it uses or may write a field it
    /// reads. A write to any row of the same (or unknown) type counts: the rows may alias.
    fn survives(&self, effects: &StmtEffects) -> bool {
        let may_alias = |a: &Option<String>, b: &Option<String>| a.is_none() || b.is_none() || a == b;
        !effects.deletes
            && self.idents.iter().all(|n| !effects.bound.contains(n))
            && self.reads.iter().all(|(read_type, read_field)| {
                !effects.written.iter().any(|(ty, field)| field == read_field && may_alias(ty, read_type))
            })
    }
}

/// Pass 5: copies a pre-yield `assume` about row states into a later `tx` that mutates those
/// rows, so the condition is re-checked under the lock (eliminates TOCTOU_INTERLEAVING_BUG).
///
/// Preconditions, per copied conjunct (`assume a and b` is split into `a`, `b`):
/// - every row it reads is locked by the target tx, which also writes or deletes one of them;
/// - no statement since the assume rebound a name it uses or may have written a field it
///   reads (e.g. an earlier `tx` that set `t.state = Done`). Otherwise the copy re-checks a
///   condition this flow itself made false, and the tx could never succeed.
#[allow(clippy::too_many_arguments)]
fn recheck_assumes_under_lock(
    target: &str,
    flow_layer: usize,
    owner_sys: Option<&str>,
    names: &SpecNames,
    entry_types: &RowTypes,
    entry_checks: &[Stmt],
    stmts: &mut [Stmt],
    changes: &mut Vec<OptChange>,
) {
    let mut types = entry_types.clone();
    let mut pending: Vec<PendingRecheck> = Vec::new();
    for check in entry_checks {
        if let StmtKind::Assume { cond } = &check.kind {
            let mut conjuncts = Vec::new();
            split_conjuncts(cond, &mut conjuncts);
            pending.extend(conjuncts.into_iter().filter_map(|c| PendingRecheck::new(c, check.loc, &types)));
        }
    }
    let mut seen_yield = false;
    for st in stmts.iter_mut() {
        match &mut st.kind {
            StmtKind::Assume { cond } if !seen_yield => {
                let mut conjuncts = Vec::new();
                split_conjuncts(cond, &mut conjuncts);
                pending.extend(conjuncts.into_iter().filter_map(|c| PendingRecheck::new(c, st.loc, &types)));
            }
            StmtKind::Tx { body, label, locks } if seen_yield => {
                let mutated = top_level_mutated_rows(body);
                let mut present: Vec<String> = Vec::new();
                for inner in body.iter() {
                    if let StmtKind::Assume { cond } = &inner.kind {
                        let mut conjuncts = Vec::new();
                        split_conjuncts(cond, &mut conjuncts);
                        present.extend(conjuncts.into_iter().map(render_expr));
                    }
                }
                let mut to_insert: Vec<Stmt> = Vec::new();
                for check in &pending {
                    let applies = check.rows.iter().all(|r| locks.contains(r))
                        && check.rows.iter().any(|r| mutated.contains(r));
                    let text = render_expr(&check.conjunct);
                    if !applies || present.contains(&text) {
                        continue;
                    }
                    changes.push(change(
                        "RECHECK_UNDER_LOCK",
                        target,
                        format!(
                            "Inserted post-yield `assume {}` re-check inside `tx` '{}' to prevent TOCTOU race",
                            text,
                            label.as_deref().unwrap_or("tx")
                        ),
                    ));
                    present.push(text);
                    to_insert.push(Stmt { loc: check.loc, kind: StmtKind::Assume { cond: check.conjunct.clone() } });
                }
                if !to_insert.is_empty() {
                    to_insert.append(body);
                    *body = to_insert;
                }
            }
            _ => {}
        }
        let mut effects = StmtEffects::default();
        collect_effects(st, flow_layer, owner_sys, names, &mut types.clone(), &mut effects);
        pending.retain(|check| check.survives(&effects));
        bind_row_types(st, flow_layer, owner_sys, names, &mut types);
        if stmt_contains_call(st) {
            seen_yield = true;
        }
    }
}

fn split_conjuncts<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    match &e.kind {
        ExprKind::Binary { op: BinaryOp::And, lhs, rhs } => {
            split_conjuncts(lhs, out);
            split_conjuncts(rhs, out);
        }
        _ => out.push(e),
    }
}

/// Outer row variables assigned or deleted inside a `tx` body (including inside nested `if`,
/// `for`, or `tx` blocks, while ignoring inner bindings that shadow an outer name).
fn top_level_mutated_rows(body: &[Stmt]) -> Vec<String> {
    let mut out = Vec::new();
    collect_mutated_outer_rows(body, &mut HashSet::new(), &mut out);
    out
}

fn collect_mutated_outer_rows(stmts: &[Stmt], shadowed: &mut HashSet<String>, out: &mut Vec<String>) {
    for s in stmts {
        match &s.kind {
            StmtKind::Assign { target_name, .. } | StmtKind::Delete { target_name, by_key: None } => {
                if !shadowed.contains(target_name) && !out.contains(target_name) {
                    out.push(target_name.clone());
                }
            }
            StmtKind::Create { var_name: Some(v), .. }
            | StmtKind::Upsert { var_name: Some(v), .. }
            | StmtKind::Query { var_name: Some(v), .. }
            | StmtKind::LetCall { var_name: v, .. } => {
                shadowed.insert(v.clone());
            }
            StmtKind::If { then_body, else_body, .. } => {
                collect_mutated_outer_rows(then_body, &mut shadowed.clone(), out);
                collect_mutated_outer_rows(else_body, &mut shadowed.clone(), out);
            }
            StmtKind::ForQuery { var_name, body, .. } => {
                let mut inner_shadowed = shadowed.clone();
                inner_shadowed.insert(var_name.clone());
                collect_mutated_outer_rows(body, &mut inner_shadowed, out);
            }
            StmtKind::Tx { body, .. } => {
                collect_mutated_outer_rows(body, shadowed, out);
            }
            _ => {}
        }
    }
}

/// Collects `(row variable, field)` for every field read. Returns false if some read is of a
/// computed row (`a.link.state`).
fn collect_field_reads(e: &Expr, out: &mut Vec<(String, String)>) -> bool {
    match &e.kind {
        ExprKind::Field { target, field, .. } => match &target.kind {
            ExprKind::Ident { name, .. } => {
                out.push((name.clone(), field.clone()));
                true
            }
            _ => false,
        },
        ExprKind::RelCall { arg0, arg1, .. } => collect_field_reads(arg0, out) && collect_field_reads(arg1, out),
        ExprKind::InGroup { actor, .. } => collect_field_reads(actor, out),
        ExprKind::Unary { operand, .. } => collect_field_reads(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => collect_field_reads(lhs, out) && collect_field_reads(rhs, out),
        ExprKind::Quant { .. } => false,
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => true,
    }
}

/// What a statement may change, at any nesting depth.
#[derive(Default)]
struct StmtEffects {
    /// Names (re)bound, including `for` variables.
    bound: HashSet<String>,
    /// `(row type, field)` assigned or upserted (`state` included); type `None` if unknown.
    written: Vec<(Option<String>, String)>,
    /// Some row may have been deleted.
    deletes: bool,
}

/// `types` are the row types in scope before `st`; nested bindings are tracked so writes
/// through them get their type.
fn collect_effects(
    st: &Stmt,
    flow_layer: usize,
    owner_sys: Option<&str>,
    names: &SpecNames,
    types: &mut RowTypes,
    out: &mut StmtEffects,
) {
    let block = |body: &[Stmt], types: &mut RowTypes, out: &mut StmtEffects| {
        for s in body {
            collect_effects(s, flow_layer, owner_sys, names, types, out);
            bind_row_types(s, flow_layer, owner_sys, names, types);
        }
    };
    match &st.kind {
        StmtKind::Assign { target_name, field_name, .. } => {
            out.written.push((types.get(target_name).cloned(), field_name.clone()));
        }
        StmtKind::Delete { .. } => out.deletes = true,
        // The callee may write cells of the rows passed to it and of rows it finds itself.
        StmtKind::Call { callee, .. } => out.add_call_writes(&names.call_access(flow_layer, owner_sys, callee)),
        StmtKind::LetCall { var_name, callee, .. } => {
            out.add_call_writes(&names.call_access(flow_layer, owner_sys, callee));
            out.bound.insert(var_name.clone());
        }
        StmtKind::Create { var_name, .. } | StmtKind::Query { var_name, .. } => {
            out.bound.extend(var_name.clone());
        }
        // An upsert may update an existing row of its type.
        StmtKind::Upsert { var_name, res_name, fields } => {
            out.bound.extend(var_name.clone());
            for field in fields.iter().map(|(f, _)| f.as_str()).chain(["state"]) {
                out.written.push((Some(res_name.clone()), field.to_string()));
            }
        }
        StmtKind::If { then_body, else_body, .. } => {
            block(then_body, &mut types.clone(), out);
            block(else_body, &mut types.clone(), out);
        }
        StmtKind::ForQuery { var_name, res_name, body, .. } => {
            out.bound.insert(var_name.clone());
            let mut body_types = types.clone();
            body_types.insert(var_name.clone(), res_name.clone());
            block(body, &mut body_types, out);
        }
        StmtKind::Tx { body, .. } => block(body, &mut types.clone(), out),
        StmtKind::Spawn { .. } | StmtKind::Return { .. } | StmtKind::Assume { .. } => {}
    }
}

impl StmtEffects {
    fn add_call_writes(&mut self, access: &CallAccess) {
        for (ty, field) in &access.writes {
            if field == DELETED {
                self.deletes = true;
            } else {
                self.written.push((ty.clone(), field.clone()));
            }
        }
    }
}

fn binary_op_symbol(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Add => "+",
        BinaryOp::Sub => "-",
        BinaryOp::Mul => "*",
        BinaryOp::Eq => "==",
        BinaryOp::Neq => "!=",
        BinaryOp::Lt => "<",
        BinaryOp::Le => "<=",
        BinaryOp::Gt => ">",
        BinaryOp::Ge => ">=",
        BinaryOp::And => "and",
        BinaryOp::Or => "or",
        BinaryOp::Implies => "->",
    }
}

/// Source-like rendering of an expression, for comparing conditions and in messages.
fn render_expr(e: &Expr) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => n.to_string(),
        ExprKind::BoolLit(b) => b.to_string(),
        ExprKind::Ident { name, .. } => name.clone(),
        ExprKind::Field { target, field, .. } => format!("{}.{}", render_expr(target), field),
        ExprKind::RelCall { name, arg0, arg1, .. } => format!("{}({}, {})", name, render_expr(arg0), render_expr(arg1)),
        ExprKind::InGroup { actor, group_name, .. } => format!("{} in {}", render_expr(actor), group_name),
        ExprKind::Unary { op: UnaryOp::Not, operand } => format!("not {}", render_expr(operand)),
        ExprKind::Unary { op: UnaryOp::Neg, operand } => format!("-{}", render_expr(operand)),
        ExprKind::Binary { op, lhs, rhs } => format!("({} {} {})", render_expr(lhs), binary_op_symbol(*op), render_expr(rhs)),
        ExprKind::Quant { is_forall, var_name, res_name, body, .. } => format!(
            "({} {}: {} => {})",
            if *is_forall { "forall" } else { "exists" },
            var_name,
            res_name,
            render_expr(body)
        ),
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

fn index_covers_cols(ix: &IndexDecl, uniq_cols: &[String]) -> bool {
    let mut matched = 0usize;
    for c in &ix.columns {
        if uniq_cols.contains(c) {
            matched += 1;
        } else {
            break;
        }
    }
    matched == uniq_cols.len()
}

fn optimize_indexes(spec: &mut Spec, resolver: &ActionResolver, changes: &mut Vec<OptChange>) {
    // Collect all queried column sets per resource along with the layer that wrote the query.
    let mut needed: Vec<(String, Vec<String>, SrcLoc, usize)> = Vec::new();
    for act in &spec.actions {
        for br in &act.branches {
            collect_needed_indexes(&br.body, br.layer_idx, &mut needed);
        }
    }
    for ra in &spec.refine_actions {
        for br in &ra.branches {
            collect_needed_indexes(&br.body, br.layer_idx, &mut needed);
        }
    }
    for ev in &spec.events {
        for h in &ev.handlers {
            collect_needed_indexes(&h.body, ev.layer_idx, &mut needed);
        }
    }

    for (res_name, cols, loc, query_layer) in needed {
        if cols.is_empty() {
            continue;
        }
        let Some(ridx) = spec
            .resources
            .iter()
            .position(|r| r.name == res_name && resolver.sees(query_layer, r.layer_idx))
        else {
            continue;
        };
        let mut uniq_cols = Vec::new();
        for c in cols {
            if !uniq_cols.contains(&c) {
                uniq_cols.push(c);
            }
        }

        // Verify every column exists on the resource or on a `refine resource` visible in `query_layer`.
        let col_visible = |col: &str| -> bool {
            col == "state"
                || spec.resources[ridx].fields.iter().any(|f| f.name == col)
                || spec.refine_resources.iter().any(|rr| {
                    rr.name == res_name
                        && resolver.sees(query_layer, rr.layer_idx)
                        && rr.added_fields.iter().any(|f| f.name == col)
                })
        };
        if !uniq_cols.iter().all(|c| col_visible(c)) {
            continue;
        }

        // Check coverage across both the base resource and any `refine resource` in `query_layer` or its ancestors.
        let covered_on_base = spec.resources[ridx].indexes.iter().any(|ix| index_covers_cols(ix, &uniq_cols));
        let covered_on_refinement = spec.refine_resources.iter().any(|rr| {
            rr.name == res_name
                && resolver.sees(query_layer, rr.layer_idx)
                && rr.added_indexes.iter().any(|ix| index_covers_cols(ix, &uniq_cols))
        });
        if covered_on_base || covered_on_refinement {
            continue;
        }

        let all_cols_on_base = uniq_cols
            .iter()
            .all(|c| c == "state" || spec.resources[ridx].fields.iter().any(|f| &f.name == c));
        let is_unresolved = spec.member_layers.layer_span.is_empty();
        let ql = resolver.clamp_layer(query_layer);
        let res_layer = resolver.clamp_layer(spec.resources[ridx].layer_idx);
        let attach_to_base = !is_unresolved || (ql == res_layer && all_cols_on_base);

        changes.push(OptChange {
            pass: "AUTO_ADD_INDEX".to_string(),
            target: format!("resource {}", res_name),
            description: format!("Added `index ({})` to cover slow read", uniq_cols.join(", ")),
        });
        let new_ix = IndexDecl {
            is_unique: false,
            columns: uniq_cols,
            loc,
        };
        if attach_to_base {
            spec.resources[ridx].indexes.push(new_ix);
        } else {
            // In an unresolved multi-layer spec where the query lives in a child layer (or
            // touches a refined column), attach the index to `refine resource` in `query_layer`
            // rather than mutating the ancestor layer's `resource`.
            if let Some(rr) = spec
                .refine_resources
                .iter_mut()
                .find(|rr| rr.name == res_name && rr.layer_idx == ql)
            {
                rr.added_indexes.push(new_ix);
            } else {
                spec.refine_resources.push(RefineResourceDecl {
                    name: res_name,
                    loc,
                    added_states: Vec::new(),
                    state_maps: Vec::new(),
                    added_fields: Vec::new(),
                    added_indexes: vec![new_ix],
                    layer_idx: ql,
                });
            }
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

    // Also prune strictly redundant non-unique prefix indexes inside `refine resource` blocks.
    let rr_snapshot = spec.refine_resources.clone();
    for (rr_idx, rr) in spec.refine_resources.iter_mut().enumerate() {
        let ancestor_indexes: Vec<&IndexDecl> = spec
            .resources
            .iter()
            .filter(|r| r.name == rr.name && resolver.sees(rr.layer_idx, r.layer_idx))
            .flat_map(|r| r.indexes.iter())
            .chain(
                rr_snapshot
                    .iter()
                    .enumerate()
                    .filter(|(other_rr_idx, other_rr)| {
                        *other_rr_idx != rr_idx
                            && other_rr.name == rr.name
                            && (other_rr.layer_idx != rr.layer_idx || *other_rr_idx < rr_idx)
                            && resolver.sees(rr.layer_idx, other_rr.layer_idx)
                    })
                    .flat_map(|(_, other_rr)| other_rr.added_indexes.iter()),
            )
            .collect();
        let local_snapshot = rr.added_indexes.clone();
        let mut keep = Vec::new();
        for (i, ix) in local_snapshot.iter().enumerate() {
            let covered_by_ancestor = !ix.is_unique
                && ancestor_indexes
                    .iter()
                    .any(|other| other.columns.len() >= ix.columns.len() && other.columns.starts_with(&ix.columns));
            let covered_locally = !ix.is_unique
                && local_snapshot.iter().enumerate().any(|(j, other)| {
                    i != j
                        && other.columns.len() >= ix.columns.len()
                        && (other.columns.len() > ix.columns.len() || j < i || other.is_unique)
                        && other.columns.starts_with(&ix.columns)
                });
            if covered_by_ancestor || covered_locally {
                changes.push(OptChange {
                    pass: "PRUNE_REDUNDANT_INDEX".to_string(),
                    target: format!("resource {}", rr.name),
                    description: format!(
                        "Removed redundant `index ({})` (already covered by a wider index)",
                        ix.columns.join(", ")
                    ),
                });
            } else {
                keep.push(ix.clone());
            }
        }
        rr.added_indexes = keep;
    }
}

fn collect_needed_indexes(stmts: &[Stmt], query_layer: usize, out: &mut Vec<(String, Vec<String>, SrcLoc, usize)>) {
    for st in stmts {
        match &st.kind {
            StmtKind::Query {
                res_name,
                filter_cols,
                ..
            } => out.push((res_name.clone(), filter_cols.clone(), st.loc, query_layer)),
            StmtKind::ForQuery {
                res_name,
                filter_cols,
                body,
                ..
            } => {
                out.push((res_name.clone(), filter_cols.clone(), st.loc, query_layer));
                collect_needed_indexes(body, query_layer, out);
            }
            StmtKind::Tx { body, .. } => collect_needed_indexes(body, query_layer, out),
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                collect_needed_indexes(then_body, query_layer, out);
                collect_needed_indexes(else_body, query_layer, out);
            }
            _ => {}
        }
    }
}

fn block_has_mutation(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Assign { .. }
        | StmtKind::Create { .. }
        | StmtKind::Upsert { .. }
        | StmtKind::Delete { .. } => true,
        StmtKind::If { then_body, else_body, .. } => {
            block_has_mutation(then_body) || block_has_mutation(else_body)
        }
        StmtKind::ForQuery { body, .. } | StmtKind::Tx { body, .. } => block_has_mutation(body),
        _ => false,
    })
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
action Ledger.Freeze(acc: Account) {
    on Ok {
        tx locks(acc) {
            acc.state = Frozen
        }
    }
}
action Ledger.FreezeVia(acc: Account) {
    on Ok {
        call Ledger.Freeze(acc)
    }
}
action Ledger.Recompute(acc: Account) -> int {
    on Ok {
        return acc.balance + 1
    }
}
action Ledger.RecomputeVia(acc: Account) -> int {
    on Ok {
        let r = call Ledger.Recompute(acc)
        return r
    }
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
    fn unused_queries_are_preserved_because_they_guard_not_found() {
        let (body, changes) = optimize_flow(
            "let a = query Account by(balance == amount)\n tx locks(acc) {\n acc.balance = 1\n }",
        );
        assert_eq!(count_pass(&changes, "DEAD_CODE_ELIMINATION"), 0, "{changes:?}");
        assert!(matches!(&body[0].kind, StmtKind::Query { var_name: Some(v), .. } if v == "a"));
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
    fn non_adjacent_duplicate_locks_deduplicate_preserving_order() {
        let (body, changes) = optimize_flow(
            "let b = query Account\n tx locks(acc, b, acc) {\n acc.balance = b.balance\n }",
        );
        assert_eq!(count_pass(&changes, "CANONICALIZE_LOCK_ORDER"), 1);
        match &body[1].kind {
            StmtKind::Tx { locks, .. } => assert_eq!(locks, &["acc".to_string(), "b".to_string()]),
            other => panic!("expected tx, got {:?}", other),
        }
    }

    #[test]
    fn nested_mutation_inside_tx_triggers_recheck_and_outbox_spawn() {
        let src = format!(
            "{}\nevent Receipt(acc: Account) {{ on Active on Frozen }}\n\
             action X(acc: Account, amount: int) {{\n    on Ok {{\n\
             assume acc.state == Active\n\
             call Ledger.Post(acc, amount)\n\
             tx \"T\" locks(acc) {{\n\
                 if amount > 0 {{\n\
                     acc.balance = acc.balance - amount\n\
                 }}\n\
             }}\n\
             spawn Receipt(acc)\n\
             }}\n}}\n",
            PRELUDE
        );
        let mut spec = Spec::default();
        parser::parse_into_spec("nested.bspec", &src, &mut spec).unwrap();
        let changes = optimize_spec(&mut spec);
        assert_eq!(count_pass(&changes, "RECHECK_UNDER_LOCK"), 1, "{changes:?}");
        assert_eq!(count_pass(&changes, "OUTBOX_ABSORB_SPAWN"), 1, "{changes:?}");
    }

    #[test]
    fn child_layer_query_on_base_field_attaches_index_to_refine_resource() {
        let src = r#"
layer base
resource Account {
    states { Active }
    initial Active
    ext_id : key
}
layer ops refines base
action Lookup(k: key) {
    on NotFound
    on ResourceUnavailable
    on Timeout
    on Ok {
        let a = query Account by(ext_id == k)
    }
}
"#;
        let mut spec = Spec::default();
        parser::parse_into_spec("ml.bspec", src, &mut spec).unwrap();
        let changes = optimize_spec(&mut spec);
        assert_eq!(count_pass(&changes, "AUTO_ADD_INDEX"), 1, "{changes:?}");
        assert!(
            spec.resources[0].indexes.is_empty(),
            "ancestor layer resource must not be mutated: {:?}",
            spec.resources[0].indexes
        );
        assert_eq!(spec.refine_resources.len(), 1);
        assert_eq!(spec.refine_resources[0].layer_idx, 1);
        assert_eq!(spec.refine_resources[0].added_indexes[0].columns, vec!["ext_id".to_string()]);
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

    fn assumes_in(stmts: &[Stmt]) -> Vec<String> {
        stmts
            .iter()
            .filter_map(|s| match &s.kind {
                StmtKind::Assume { cond } => Some(render_expr(cond)),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn recheck_copies_only_still_true_conjuncts_about_locked_rows() {
        // After tx A sets `t.state = Done`, `t.state == Pending` is false: copying it (or the
        // whole conjunction) into tx B would make B always fail.
        let (body, changes) = optimize_flow(
            "assume acc.state == Active and t.state == Pending\n call Ledger.Post(acc, amount)\n \
             tx \"A\" locks(t) {\n t.state = Done\n }\n call Ledger.Post(acc, amount)\n \
             tx \"B\" locks(acc) {\n acc.balance = 0\n }",
        );
        assert_eq!(count_pass(&changes, "RECHECK_UNDER_LOCK"), 2, "{changes:?}");
        assert_eq!(assumes_in(tx_body(&body[2])), ["(t.state == Pending)"]);
        assert_eq!(assumes_in(tx_body(&body[4])), ["(acc.state == Active)"]);
    }

    #[test]
    fn recheck_skips_conjuncts_written_through_a_possible_alias() {
        // `b` may be the same row as `acc`, so after `b.state = Frozen` the assume may be false.
        let (_, changes) = optimize_flow(
            "assume acc.state == Active\n let b = query Account by(balance == amount)\n call Ledger.Post(acc, amount)\n \
             tx locks(b) {\n b.state = Frozen\n }\n call Ledger.Post(acc, amount)\n tx locks(acc) {\n acc.balance = 0\n }",
        );
        assert_eq!(count_pass(&changes, "RECHECK_UNDER_LOCK"), 0, "{changes:?}");
    }

    #[test]
    fn constant_if_whose_branch_binds_names_is_not_folded() {
        // Folding would make the later `locks(acc)` lock the queried row, not the parameter.
        let (body, changes) = optimize_flow(
            "if true {\n let b = query Account by(balance == amount)\n assume b.balance > 0\n }\n tx locks(acc) {\n acc.balance = 0\n }",
        );
        assert_eq!(count_pass(&changes, "DEAD_CODE_ELIMINATION"), 0, "{changes:?}");
        assert!(matches!(body[0].kind, StmtKind::If { .. }));
        // A `tx` inside the branch is not a scope: its bindings would leak too.
        let (_, changes) = optimize_flow("if false {\n } else {\n tx {\n let b = create Transfer {}\n }\n }");
        assert_eq!(count_pass(&changes, "DEAD_CODE_ELIMINATION"), 0, "{changes:?}");
        // Without bindings the branch is folded.
        let (body, changes) = optimize_flow("if false {\n assume amount > 0\n } else {\n assume amount < 0\n }");
        assert_eq!(count_pass(&changes, "DEAD_CODE_ELIMINATION"), 1, "{changes:?}");
        assert_eq!(assumes_in(&body), ["(amount < 0)"]);
    }

    #[test]
    fn coalesce_keeps_tx_whose_locks_use_a_binding_of_the_first() {
        // Merged, `locks(t2)` would be acquired before `t2` is bound.
        let (body, changes) = optimize_flow(
            "tx \"A\" locks(acc) {\n acc.balance = 1\n let t2 = create Transfer {}\n }\n tx \"B\" locks(t2) {\n t2.state = Done\n }",
        );
        assert_eq!(count_pass(&changes, "COALESCE_ADJACENT_TX"), 0, "{changes:?}");
        assert_eq!(body.len(), 2);
    }

    #[test]
    fn hoist_keeps_call_rebinding_a_lock_variable() {
        // Hoisted, `let b = call` would run before the tx and `locks(b)` would lock its result.
        let (_, changes) = optimize_flow(
            "let b = query Account by(balance == amount)\n tx \"T\" locks(b) {\n let b = call Ledger.FindAccount(amount)\n b.balance = 0\n }",
        );
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 0, "{changes:?}");
    }

    #[test]
    fn hoist_keeps_call_reading_fields_of_a_possibly_aliased_row() {
        // `b` is an Account like the locked `acc` and may be the same row.
        let (_, changes) = optimize_flow(
            "let b = query Account by(balance == amount)\n tx \"T\" locks(acc) {\n call Ledger.Post(b, b.balance)\n acc.balance = 0\n }",
        );
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 0, "{changes:?}");
        // A Transfer cannot alias the locked Account.
        let (_, changes) = optimize_flow(
            "tx \"T\" locks(acc) {\n call Ledger.Post(acc, t.state)\n acc.balance = 0\n }",
        );
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 1, "{changes:?}");
    }

    /// Optimizes a resolved, sema-clean spec and checks that the result still passes sema and
    /// that every flow keeps its effect trace (see `effect_trace`). Returns the problems.
    fn check_optimization_preserves_flows(label: &str, spec: &Spec) -> Vec<String> {
        let mut optimized = spec.clone();
        optimize_spec(&mut optimized);
        let mut problems = Vec::new();
        if let Err(errors) = crate::sema::sema_check(label, &mut optimized.clone()) {
            problems.push(format!("{label}: optimized spec fails sema: {errors:?}"));
        }
        problems.extend(rewrite_problems(spec, &optimized).into_iter().map(|p| format!("{label} / {p}")));
        problems
    }

    /// Parses, resolves and sema-checks a spec source; `None` if it is not a valid spec.
    fn resolved_spec(label: &str, src: &str) -> Option<Spec> {
        let mut spec = Spec::default();
        parser::parse_into_spec(label, src, &mut spec).ok()?;
        crate::layers::resolve_layers(label, &mut spec, None).ok()?;
        crate::sema::sema_check(label, &mut spec).ok()?;
        Some(spec)
    }

    fn spec_files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                spec_files(&path, out);
            } else if path.extension().is_some_and(|e| e == "bspec") {
                out.push(path);
            }
        }
    }

    #[test]
    fn optimized_flows_keep_their_effects() {
        // Some specs probe the parser's nesting cap.
        crate::deep_stack::run_with_deep_stack(check_all_repository_specs);
    }

    fn check_all_repository_specs() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut files = Vec::new();
        spec_files(&root.join("tests/specs"), &mut files);
        spec_files(&root.join("examples"), &mut files);
        files.sort();
        let mut checked = 0;
        let mut problems = Vec::new();
        for path in &files {
            let mut spec = Spec::default();
            if crate::load_file_recursive(path, &mut HashSet::new(), &mut spec).is_err() {
                continue;
            }
            let label = path.display().to_string();
            if crate::layers::resolve_layers(&label, &mut spec, None).is_err() || crate::sema::sema_check(&label, &mut spec).is_err() {
                continue;
            }
            checked += 1;
            problems.extend(check_optimization_preserves_flows(&label, &spec));
        }
        assert!(checked > 50, "only {checked} specs checked");
        assert!(problems.is_empty(), "{}", problems.join("\n"));
    }

    /// The flows the reviewer found to be miscompiled, as full specs.
    #[test]
    fn optimized_reviewer_flows_keep_their_effects() {
        let flows = [
            "assume acc.state == Active\n call Ledger.Post(acc, amount)\n tx \"A\" locks(acc) {\n acc.state = Frozen\n }\n call Ledger.Post(acc, amount)\n tx \"B\" locks(acc) {\n acc.balance = 0\n }",
            "assume acc.state == Active and t.state == Pending\n call Ledger.Post(acc, amount)\n tx \"A\" locks(t) {\n t.state = Done\n }\n call Ledger.Post(acc, amount)\n tx \"B\" locks(acc) {\n acc.balance = 0\n }",
            "if true {\n let b = query Account by(balance == amount)\n assume b.balance > 0\n }\n tx locks(acc) {\n acc.balance = 0\n }",
            "tx \"A\" locks(acc) {\n acc.balance = 1\n let t2 = create Transfer {}\n }\n tx \"B\" locks(t2) {\n t2.state = Done\n }",
            "let b = query Account by(balance == amount)\n tx \"T\" locks(acc) {\n call Ledger.Post(b, b.balance)\n acc.balance = acc.balance - amount\n }",
            "tx \"T\" locks(acc) {\n call Ledger.Post(acc, amount)\n acc.balance = 1\n let r = call Ledger.Post(acc, amount)\n }\n spawn Done(acc)",
        ];
        for flow in flows {
            let src = format!(
                "{PRELUDE}\nevent Done(acc: Account) {{\n    on Active\n}}\naction X(acc: Account, t: Transfer, amount: int) {{\n    on Ok {{\n{flow}\n    }}\n}}\n"
            );
            let spec = resolved_spec("test.bspec", &src).unwrap_or_else(|| panic!("spec is valid:\n{src}"));
            let problems = check_optimization_preserves_flows("test.bspec", &spec);
            assert!(problems.is_empty(), "{flow}\n{}", problems.join("\n"));
        }
    }

    #[test]
    fn recheck_is_not_copied_after_a_call_that_writes_the_row() {
        // `Ledger.Freeze` sets `acc.state = Frozen`, so re-checking `Active` afterwards would
        // make the tx always fail. Also through a nested call.
        for callee in ["Ledger.Freeze", "Ledger.FreezeVia"] {
            let (_, changes) = optimize_flow(&format!(
                "assume acc.state == Active\n call {callee}(acc)\n tx \"W\" locks(acc) {{\n acc.balance = 1\n }}"
            ));
            assert_eq!(count_pass(&changes, "RECHECK_UNDER_LOCK"), 0, "{callee}: {changes:?}");
        }
        // A call that only reads the row leaves the condition true: the re-check is inserted.
        let (_, changes) = optimize_flow(
            "assume acc.state == Active\n let r = call Ledger.Recompute(acc)\n tx \"W\" locks(acc) {\n acc.balance = r\n }",
        );
        assert_eq!(count_pass(&changes, "RECHECK_UNDER_LOCK"), 1, "{changes:?}");
    }

    #[test]
    fn hoist_keeps_call_that_writes_a_locked_row() {
        // Hoisted, `Freeze` would run before the tx and the copied `Active` re-check would be
        // impossible; it also changes the row without the lock.
        let (body, changes) = optimize_flow(
            "assume acc.state == Active\n tx \"W\" locks(acc) {\n call Ledger.Freeze(acc)\n acc.balance = 1\n }",
        );
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 0, "{changes:?}");
        assert_eq!(count_pass(&changes, "RECHECK_UNDER_LOCK"), 0, "{changes:?}");
        assert!(matches!(tx_body(&body[1])[0].kind, StmtKind::Call { .. }));
    }

    #[test]
    fn hoist_keeps_call_whose_callee_reads_a_locked_row() {
        // Hoisted, the callee reads `acc.balance` without the lock: lost update.
        for callee in ["Ledger.Recompute", "Ledger.RecomputeVia"] {
            let (_, changes) = optimize_flow(&format!(
                "tx \"B\" locks(acc) {{\n let nb = call {callee}(acc)\n acc.balance = nb\n }}"
            ));
            assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 0, "{callee}: {changes:?}");
        }
        // Also for a possibly aliased Account and for a table lock.
        for flow in [
            "let b = query Account by(balance == amount)\n tx locks(acc) {\n let nb = call Ledger.Recompute(b)\n acc.balance = nb\n }",
            "tx locks(Account) {\n let nb = call Ledger.Recompute(acc)\n acc.balance = nb\n }",
        ] {
            let (_, changes) = optimize_flow(flow);
            assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 0, "{flow}: {changes:?}");
        }
        // A callee touching only other types may still be hoisted.
        let (_, changes) =
            optimize_flow("tx locks(t) {\n let nb = call Ledger.Recompute(acc)\n t.state = Done\n }");
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 1, "{changes:?}");
    }

    /// `Tick` checks `j.state` only through dispatch; the remote call inside the tx is hoisted.
    const DISPATCH_SPEC: &str = r#"
system Core
system Ops
resource Job { states { Open, Closed } initial Open  n : int  m : int }
action Ops.Ping(n: int) { on ResourceUnavailable on Timeout on Ok }
system Core
event Tick(j: Job) {
  on Open {
    tx "w" locks(j) {
      call Ops.Ping(1)
      j.n = 1
    }
  }
  on Closed
}
"#;

    #[test]
    fn event_dispatch_is_rechecked_under_lock() {
        let mut spec = resolved_spec("ev.bspec", DISPATCH_SPEC).expect("valid spec");
        let original = spec.clone();
        let changes = optimize_spec(&mut spec);
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 1, "{changes:?}");
        assert_eq!(count_pass(&changes, "RECHECK_UNDER_LOCK"), 1, "{changes:?}");
        let body = &spec.events[0].handlers[0].body;
        assert_eq!(assumes_in(tx_body(&body[1])), ["(j.state == Open)"]);
        assert!(rewrite_problems(&original, &spec).is_empty(), "{:?}", rewrite_problems(&original, &spec));
        // The rewritten spec is still valid (the synthesized condition resolves).
        assert!(crate::sema::sema_check("ev.bspec", &mut spec).is_ok());
    }

    /// Effect traces of `flow` before and after a hand-made `rewritten` version of it.
    fn hand_rewrite_problem(flow: &str, rewritten: &str) -> Option<String> {
        let parse = |flow: &str| {
            let src = format!("{PRELUDE}\naction X(acc: Account, t: Transfer, amount: int) {{\n    on Ok {{\n{flow}\n    }}\n}}\n");
            resolved_spec("test.bspec", &src).unwrap_or_else(|| panic!("spec is valid:\n{src}"))
        };
        let (original, rewritten) = (parse(flow), parse(rewritten));
        rewrite_problems(&original, &rewritten).into_iter().next()
    }

    #[test]
    fn effect_trace_rejects_recheck_made_false_by_a_call() {
        // Lines must match for the bindings to line up: keep the statements on the same lines.
        let problem = hand_rewrite_problem(
            "assume acc.state == Active\n call Ledger.Freeze(acc)\n tx \"W\" locks(acc) {\n acc.balance = 1\n }",
            "assume acc.state == Active\n call Ledger.Freeze(acc)\n tx \"W\" locks(acc) {\n acc.balance = 1\n assume acc.state == Active }",
        );
        assert!(problem.is_some_and(|p| p.contains("made false")));
    }

    #[test]
    fn effect_trace_rejects_hoisting_a_call_that_touches_a_locked_row() {
        let problem = hand_rewrite_problem(
            "tx \"B\" locks(acc) {\n let nb = call Ledger.Recompute(acc)\n acc.balance = nb\n }",
            "tx \"B\" {\n let nb = call Ledger.Recompute(acc)\n }\n tx locks(acc) { acc.balance = nb\n }",
        );
        assert!(problem.is_some_and(|p| p.contains("may only lose locks")));
        // Losing the lock is fine when the callee does not touch the locked type.
        let problem = hand_rewrite_problem(
            "tx \"B\" locks(t) {\n let nb = call Ledger.Recompute(acc)\n t.state = Done\n }",
            "tx \"B\" {\n let nb = call Ledger.Recompute(acc)\n }\n tx locks(t) { t.state = Done\n }",
        );
        assert_eq!(problem, None);
    }

    #[test]
    fn effect_trace_accepts_only_rechecks_of_the_dispatch_condition() {
        let mut spec = resolved_spec("ev.bspec", DISPATCH_SPEC).expect("valid spec");
        let original = spec.clone();
        let StmtKind::Tx { body, .. } = &mut spec.events[0].handlers[0].body[0].kind else { panic!("expected tx") };
        let check = |state: &str| {
            let src = DISPATCH_SPEC.replace("j.n = 1", &format!("assume j.state == {state}\n      j.n = 1"));
            let parsed = resolved_spec("ev.bspec", &src).expect("valid spec");
            let StmtKind::Tx { body, .. } = &parsed.events[0].handlers[0].body[0].kind else { panic!("expected tx") };
            body[1].clone()
        };
        body.insert(0, check("Open"));
        assert!(rewrite_problems(&original, &spec).is_empty(), "{:?}", rewrite_problems(&original, &spec));
        let StmtKind::Tx { body, .. } = &mut spec.events[0].handlers[0].body[0].kind else { panic!("expected tx") };
        body[0] = check("Closed");
        assert_eq!(rewrite_problems(&original, &spec).len(), 1);
    }

    /// The prelude of the hand-built rewrites from the fourth review (`rewrite_problems` is the
    /// safety gate, so it must reject them even though no pass produces them today).
    const REWRITE_CASE_PRELUDE: &str = r#"subsystem S
layer test
group InternalSystem
system Core in InternalSystem
resource Account {
    states { Active, Frozen }
    initial Active
    k : int
    balance : int
}
event Notify(a: Account) {
    on Active
    on Frozen
}
system Core
"#;

    /// `rewrite_problems` between two versions of the action `action` (statements must stay on
    /// the same lines for the bindings to line up).
    fn hand_rewrite_problems(action: &str, rewritten: &str) -> Vec<String> {
        let parse = |action: &str| {
            let src = format!("{REWRITE_CASE_PRELUDE}{action}");
            resolved_spec("case.bspec", &src).unwrap_or_else(|| panic!("spec is valid:\n{src}"))
        };
        rewrite_problems(&parse(action), &parse(rewritten))
    }

    #[test]
    fn effect_trace_rejects_a_changed_or_dropped_query() {
        let pay = |key: &str, extra: &str| {
            format!(
                "action Pay(x: int, y: int) {{\n    on Ok {{\n        let a = query Account by(k == {key})\n{extra}\n        tx \"T\" locks(a) {{\n            a.balance = 0\n        }}\n    }}\n}}\n"
            )
        };
        assert_eq!(hand_rewrite_problems(&pay("x", ""), &pay("y", "")).len(), 1);
        // Dropping an unused query is also rejected because `query` terminates with `NotFound` when no row matches.
        assert_eq!(hand_rewrite_problems(&pay("x", "        let b = query Account by(k == y)"), &pay("x", "")).len(), 1);
    }

    #[test]
    fn header_calls_are_tracked_for_hoisting_recheck_and_effect_trace() {
        // `Ledger.ViaHeader` calls `Ledger.Freeze` only via its action header `calls` list.
        // Calling `Ledger.ViaHeader(acc)` therefore touches & mutates `Account.state`, so it must
        // neither be hoisted out of `tx locks(acc)` nor have `assume acc.state == Active` copied past it.
        let src = format!(
            "{PRELUDE}\n\
             action Ledger.ViaHeader() calls Ledger.Freeze {{\n    on Ok\n}}\n\
             action Payments.TryHoist(acc: Account) {{\n    on Ok {{\n        tx \"T\" locks(acc) {{\n            call Ledger.ViaHeader()\n            acc.balance = 1\n        }}\n    }}\n}}\n\
             action Payments.TryRecheck(acc: Account) {{\n    on Ok {{\n        assume acc.state == Active\n        call Ledger.ViaHeader()\n        tx \"W\" locks(acc) {{\n            acc.balance = 2\n        }}\n    }}\n}}\n"
        );
        let mut spec = resolved_spec("hdr.bspec", &src).expect("valid spec");
        let original = spec.clone();
        let changes = optimize_spec(&mut spec);
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 0, "{changes:?}");
        assert_eq!(count_pass(&changes, "RECHECK_UNDER_LOCK"), 0, "{changes:?}");
        assert!(rewrite_problems(&original, &spec).is_empty());

        // Dropping an action-level or event-level header `calls` is caught by `effect_trace`.
        let with_hdr = format!(
            "{REWRITE_CASE_PRELUDE}\n\
             action Helper(a: Account) {{ on Ok }}\n\
             action Main(a: Account) calls Helper {{ on Ok }}\n\
             event Ev(a: Account) calls Helper {{ on Active on Frozen }}\n"
        );
        let dropped_act_hdr = with_hdr.replace("action Main(a: Account) calls Helper", "action Main(a: Account)");
        let dropped_ev_hdr = with_hdr.replace("event Ev(a: Account) calls Helper", "event Ev(a: Account)");
        let orig = resolved_spec("h1.bspec", &with_hdr).unwrap();
        assert_eq!(rewrite_problems(&orig, &resolved_spec("h2.bspec", &dropped_act_hdr).unwrap()).len(), 1);
        assert_eq!(rewrite_problems(&orig, &resolved_spec("h3.bspec", &dropped_ev_hdr).unwrap()).len(), 2);
    }

    #[test]
    fn unresolved_multilayer_spec_optimizes_refinements_and_attaches_indexes_to_right_layer() {
        let src = r#"
layer base
system Core
system Ops
resource Account {
    states { Active }
    initial Active
    balance : int
}
action Ops.Ping(n: int) { on ResourceUnavailable on Timeout on Ok }
system Core
action Run(a: Account) {
    on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout
    on RuleViolation("E1") {
        tx "t1" locks(a) { if true { a.balance = 1 } }
    }
    on RuleViolation("E2") {
        tx "t2" locks(a) { a.balance = 2 }
    }
    on Ok
}

layer leaf refines base
refine resource Account {
    tier : int
}
refine action Run {
    on Ok {
        let q = query Account by(tier == 1)
        tx "w" locks(a) {
            call Ops.Ping(1)
            a.balance = 0
        }
    }
}
"#;
        let mut spec = Spec::default();
        parser::parse_into_spec("ml.bspec", src, &mut spec).expect("parses");
        let original = spec.clone();
        let changes = optimize_spec(&mut spec);

        // 1. Constant `if true` inside `tx` in `on RuleViolation("E1")` was folded, with subcode in target.
        assert!(
            changes.iter().any(|c| c.pass == "DEAD_CODE_ELIMINATION" && c.target.contains("on RuleViolation(\"E1\")")),
            "{changes:?}"
        );
        // 2. Cross-system call inside `refine action Run` was hoisted.
        assert_eq!(count_pass(&changes, "HOIST_CROSS_SYSTEM_CALL"), 1, "{changes:?}");
        // 3. Index on lower-layer field `tier` was attached to `refine resource Account` in `leaf`, NOT base `resource Account`.
        assert!(spec.resources[0].indexes.is_empty(), "base resource must not get lower-layer index: {:?}", spec.resources[0].indexes);
        assert_eq!(spec.refine_resources[0].added_indexes.len(), 1);
        assert_eq!(spec.refine_resources[0].added_indexes[0].columns, vec!["tier".to_string()]);
        // 4. Effect trace over unresolved spec accepts the rewrite, and BOTH base and leaf views resolve & pass sema!
        assert!(rewrite_problems(&original, &spec).is_empty(), "{:?}", rewrite_problems(&original, &spec));
        for view in ["base", "leaf"] {
            let mut v = spec.clone();
            crate::layers::resolve_layers("ml.bspec", &mut v, Some(view)).expect("resolves");
            crate::sema::sema_check("ml.bspec", &mut v).expect("passes sema");
        }
    }

    #[test]
    fn effect_trace_rejects_dropped_header_spawns() {
        let pay = |header: &str, body_spawn: &str| {
            format!(
                "action Pay(a: Account) {{\n    on Ok{header} {{\n        tx \"T\" locks(a) {{\n            a.balance = 0\n{body_spawn}\n        }}\n    }}\n}}\n"
            )
        };
        // `on Ok spawns Notify` publishes Notify when the branch completes.
        let problems = hand_rewrite_problems(&pay(" spawns Notify", ""), &pay("", ""));
        assert!(problems.len() == 1 && problems[0].contains("Header"), "{problems:?}");
        // A header spawn the body makes itself is published there (sema lists body spawns in
        // the header too), so the header adds nothing to drop.
        let spawn = "            spawn Notify(a)";
        assert!(hand_rewrite_problems(&pay(" spawns Notify", spawn), &pay("", spawn)).is_empty());
    }

    #[test]
    fn effect_trace_rejects_split_transactions() {
        let one_tx = "action Move(a: Account, b: Account, n: int) {\n    on Ok {\n        tx \"T\" locks(a, b) {\n            a.balance = a.balance - n\n            b.balance = b.balance + n\n        }\n    }\n}\n";
        let two_txs = "action Move(a: Account, b: Account, n: int) {\n    on Ok {\n        tx \"T\" locks(a, b) {\n            a.balance = a.balance - n\n        } tx \"U\" locks(a, b) {\n            b.balance = b.balance + n\n        }\n    }\n}\n";
        let problems = hand_rewrite_problems(one_tx, two_txs);
        assert!(problems.len() == 1 && problems[0].contains("not split"), "{problems:?}");
        // Merging them (coalescing) is allowed.
        assert!(hand_rewrite_problems(two_txs, one_tx).is_empty());
        // A write may not leave an (unlocked) transaction, nor enter one.
        let in_tx = "action W(a: Account) {\n    on Ok {\n        tx {\n            a.balance = 1\n        }\n    }\n}\n";
        let no_tx = "action W(a: Account) {\n    on Ok {\n        \n            a.balance = 1\n        \n    }\n}\n";
        assert_eq!(hand_rewrite_problems(in_tx, no_tx).len(), 1);
        assert_eq!(hand_rewrite_problems(no_tx, in_tx).len(), 1);
    }

    #[test]
    fn effect_trace_rejects_an_assume_moved_out_of_its_lock() {
        let locked = "action Debit(a: Account, n: int) {\n    on Ok {\n        tx \"T\" locks(a) {\n            assume a.balance >= n\n            a.balance = a.balance - n\n        }\n    }\n}\n";
        let unlocked = "action Debit(a: Account, n: int) {\n    on Ok {\n        assume a.balance >= n\n        tx \"T\" locks(a) {\n            a.balance = a.balance - n\n        }\n    }\n}\n";
        assert_eq!(hand_rewrite_problems(locked, unlocked).len(), 1);
        // Moving it under the lock only makes the check stronger.
        assert!(hand_rewrite_problems(unlocked, locked).is_empty());
    }

    #[test]
    fn effect_trace_rejects_recheck_made_false_by_an_upsert() {
        let fix = |upserted: &str, recheck: &str| {
            format!(
                "action Fix(a: Account) {{\n    on Ok {{\n        assume a.balance > 0\n        tx \"U\" {{\n            upsert Account {{ {upserted} }}\n        }}\n        tx \"T\" locks(a) {{\n{recheck}\n            a.state = Frozen\n        }}\n    }}\n}}\n"
            )
        };
        let recheck = "            assume a.balance > 0";
        let problems = hand_rewrite_problems(&fix("k: 1, balance: 0", ""), &fix("k: 1, balance: 0", recheck));
        assert!(problems.len() == 1 && problems[0].contains("balance > 0"), "{problems:?}");
        // An upsert that does not set the field leaves the re-check valid.
        assert!(hand_rewrite_problems(&fix("k: 1", ""), &fix("k: 1", recheck)).is_empty());
    }

    /// Whole specs from the third review: a call that writes or reads the locked row
    /// (rc1, rc2, lu) and event dispatch as the only state check (ev1, ev2).
    const REVIEWER_SPECS: &[(&str, &str)] = &[
        ("rc1", r#"system Core
resource Job { states { Open, Closed } initial Open  n : int }
action Core.Close(j: Job) { on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout on Ok { tx "c" locks(j) { j.state = Closed } } }
action Core.Run(j: Job) {
  on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout
  on Ok {
    assume j.state == Open
    call Core.Close(j)
    tx "w" locks(j) { j.n = 1 }
  }
}
"#),
        ("rc2", r#"system Core
system Ops
resource Job { states { Open, Closed } initial Open  n : int }
permission PC on Ops.Close(actor, j) { actor == Core }
action Ops.Close(j: Job) { on Unauthorized on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout on Ok { tx "c" locks(j) { j.state = Closed } } }
action Core.Run(j: Job) {
  on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout on Unauthorized
  on Ok {
    assume j.state == Open
    tx "w" locks(j) {
      call Ops.Close(j)
      j.n = 1
    }
  }
}
"#),
        ("lu", r#"system Core
system Ledger
resource Account { states { Active } initial Active  balance : int }
permission PL on Ledger.Recompute(actor, a) { actor == Core }
action Ledger.Recompute(a: Account) -> int { on Unauthorized on NotFound on ResourceUnavailable on Timeout on Ok { return a.balance + 1 } }
action Core.Bump(a: Account) {
  on Unauthorized on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout
  on Ok {
    tx "b" locks(a) {
      let nb = call Ledger.Recompute(a)
      a.balance = nb
    }
  }
}
"#),
        ("ev1", r#"system Core
system Ops
resource Job { states { Open, Closed } initial Open  n : int  m : int }
permission PC on Ops.Close(actor, j) { actor == Core }
action Ops.Close(j: Job) { on Unauthorized on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout on Ok { tx "c" locks(j) { j.state = Closed } } }
action Ops.Ping(n: int) { on ResourceUnavailable on Timeout on Ok }
system Core
event Tick(j: Job) {
  on Open {
    tx "w" locks(j) {
      call Ops.Ping(1)
      j.n = 1
    }
  }
  on Closed
}
"#),
        ("ev2", r#"system Core
system Ops
resource Job { states { Open, Closed } initial Open  n : int  m : int }
permission PC on Ops.Close(actor, j) { actor == Core }
action Ops.Close(j: Job) { on Unauthorized on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout on Ok { tx "c" locks(j) { j.state = Closed } } }
action Ops.Ping(n: int) { on ResourceUnavailable on Timeout on Ok }
system Core
event Tick(j: Job) {
  on Open {
    tx "w" locks(j) {
      call Ops.Ping(1)
      j.n = 1
    }
  }
  on Closed {
    call Ops.Ping(2)
    tx "x" locks(j) { j.m = 1 }
  }
}
"#),
    ];

    #[test]
    fn optimized_reviewer_specs_keep_their_effects() {
        for (name, src) in REVIEWER_SPECS {
            let spec = resolved_spec(name, src).unwrap_or_else(|| panic!("{name} is valid"));
            let problems = check_optimization_preserves_flows(name, &spec);
            assert!(problems.is_empty(), "{}", problems.join("\n"));
        }
    }

    #[test]
    fn introduced_findings_count_each_branch_separately() {
        let finding = |branch: &str| VerifyFinding {
            kind: "TOCTOU_INTERLEAVING_BUG".to_string(),
            subject: "Tick".to_string(),
            branch: Some(branch.to_string()),
            rule: None,
            loc: crate::ast::SrcLoc { line: 0, col: 0, file: 0 },
            message: String::new(),
            counterexample_json: None,
        };
        // A new finding in `on Open` is not hidden by an existing one in `on Closed`.
        let before = vec![finding("on Closed")];
        let after = vec![finding("on Closed"), finding("on Open")];
        let introduced = findings_introduced(&before, &after);
        assert_eq!(introduced.len(), 1);
        assert_eq!(introduced[0].branch.as_deref(), Some("on Open"));
        // Nor is a second finding in the same branch.
        assert_eq!(findings_introduced(&before, &[finding("on Closed"), finding("on Closed")]).len(), 1);
        // Moved findings (other line) are not new.
        let mut moved = finding("on Closed");
        moved.loc.line = 9;
        assert!(findings_introduced(&before, &[moved]).is_empty());
    }

    #[test]
    fn introduced_findings_compare_what_the_finding_is_about() {
        let finding = |message: &str| VerifyFinding {
            kind: "TOCTOU_INTERLEAVING_BUG".to_string(),
            subject: "Sweep".to_string(),
            branch: Some("on Ok".to_string()),
            rule: None,
            loc: crate::ast::SrcLoc { line: 0, col: 0, file: 0 },
            message: message.to_string(),
            counterexample_json: None,
        };
        // A rewrite that fixes the finding on row 'a' but introduces one on row 'b' is rejected.
        let before = vec![finding("Stale state check on 'a' (Account) before the write.")];
        let after = vec![finding("Stale state check on 'b' (Account) before the write.")];
        assert_eq!(findings_introduced(&before, &after).len(), 1);
        // A finding that now names a merged transaction ('T' coalesced with 'U') is the same one.
        let before = vec![finding("Call 'Post' inside transaction 'T'.")];
        assert!(findings_introduced(&before, &[finding("Call 'Post' inside transaction 'T+U'.")]).is_empty());
        assert_eq!(findings_introduced(&before, &[finding("Call 'Post' inside transaction 'V+U'.")]).len(), 1);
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
