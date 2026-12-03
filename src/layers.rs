use crate::ast::*;

/// Composes layers up to `target_layer` (or the only leaf layer if `None`; several leaves
/// are then an error, see `leaf_layer_names`),
/// applies `refine resource` / `refine action`, validates `map state` and
/// `delegate to` completeness, and computes per-action `required_env_faults`.
pub fn resolve_layers(
    filename: &str,
    spec: &mut Spec,
    target_layer_name: Option<&str>,
) -> Result<usize, Vec<String>> {
    let names = SourceNames::new(filename, spec);
    let mut errors = Vec::new();
    canonicalize_declared_names(spec);

    if spec.layers.is_empty() {
        spec.layers.push(LayerDecl {
            name: "default".to_string(),
            parent_name: None,
            parent_idx: None,
            loc: SrcLoc { line: 1, col: 1, file: 0 },
            is_implicit: true,
        });
    }

    // 1. Reject layer-less declarations mixed with layers (they would be silently dropped),
    //    resolve parent links, and stop on cycles (the parent chain walk below would never end).
    check_no_implicit_layer_among_explicit(&names, spec, &mut errors);
    link_layer_parents(&names, spec, &mut errors);
    check_refinement_cycles(&names, spec, &mut errors);
    if !errors.is_empty() {
        return Err(errors);
    }

    // 2. Resolve target layer index (default: deepest leaf layer).
    let target_idx = if let Some(name) = target_layer_name {
        match spec.layers.iter().position(|l| l.name == name) {
            Some(idx) => idx,
            None => {
                errors.push(format!("{}: layer error: unknown layer '{}'", names.fallback(), name));
                return Err(errors);
            }
        }
    } else {
        // Without a target there must be exactly one leaf view; picking one of several would
        // silently leave the other leaves (and their ancestors' content) unverified.
        let leaves = leaf_layer_indices(&spec.layers);
        match leaves.as_slice() {
            [only] => *only,
            _ => {
                let leaf_names: Vec<&str> = leaves.iter().map(|&i| spec.layers[i].name.as_str()).collect();
                errors.push(format!(
                    "{}: layer error: the spec has {} leaf layers ({}); choose one with --layer",
                    names.fallback(),
                    leaves.len(),
                    leaf_names.join(", ")
                ));
                return Err(errors);
            }
        }
    };

    // Build ordered chain from root -> ... -> target_idx.
    let mut chain = Vec::new();
    let mut cur = Some(target_idx);
    while let Some(idx) = cur {
        chain.push(idx);
        cur = spec.layers[idx].parent_idx;
    }
    chain.reverse();

    let in_chain = |lidx: usize| -> bool { chain.contains(&lidx) };
    let is_bottom_layer = !spec.layers.iter().any(|l| l.parent_idx == Some(target_idx));

    // 3. Resolve delegate targets; delegation only ever goes upward to an ancestor layer.
    for d in &mut spec.delegates {
        let Some(tidx) = spec.layers.iter().position(|l| l.name == d.target_layer_name) else {
            errors.push(format!(
                "{}: delegation error: unknown target layer '{}'",
                names.at(d.loc),
                d.target_layer_name
            ));
            continue;
        };
        if tidx == d.from_layer || !is_ancestor_or_same(&spec.layers, d.from_layer, tidx) {
            errors.push(format!(
                "{}: delegation error: layer '{}' can only delegate to an ancestor layer, but '{}' is not one",
                names.at(d.loc),
                spec.layers[d.from_layer].name,
                d.target_layer_name
            ));
            continue;
        }
        d.target_layer_idx = Some(tidx);
    }
    canonicalize_layer_references(&names, spec, &mut errors);
    for d in spec.delegates.iter().filter(|d| d.target_layer_idx.is_some()) {
        check_delegated_faults_declared(&names, spec, d, &mut errors);
    }

    // 4. Validate delegation completeness (for every delegation whose target is in the active chain).
    //    Also track which EnvFault categories are delegated into `target_idx`.
    for d in &spec.delegates {
        let Some(tidx) = d.target_layer_idx else {
            continue;
        };
        // Only check delegations whose target is in the active chain (and if checking full stack, all of them).
        if !in_chain(tidx) {
            continue;
        }
        for item in &d.items {
            match item {
                DelegateItem::ActionCategories {
                    action_name,
                    categories,
                    loc,
                } => {
                    for cat in categories {
                        let handled = layer_or_ancestor_handles_action_cat(
                            spec,
                            tidx,
                            action_name,
                            cat,
                        );
                        if !handled {
                            errors.push(format!(
                                "{}: UNHANDLED_DELEGATION: category '{}' on action '{}' was delegated from '{}' to '{}' but is never handled",
                                names.at(*loc),
                                cat.as_str(),
                                action_name,
                                spec.layers[d.from_layer].name,
                                spec.layers[tidx].name
                            ));
                        }
                    }
                }
                DelegateItem::Event { event_name, loc } => {
                    let handled = layer_or_ancestor_handles_event(spec, tidx, event_name);
                    if !handled {
                        errors.push(format!(
                            "{}: UNHANDLED_DELEGATION: event '{}' was delegated from '{}' to '{}' but has no handler in '{}'",
                            names.at(*loc),
                            event_name,
                            spec.layers[d.from_layer].name,
                            spec.layers[tidx].name,
                            spec.layers[tidx].name
                        ));
                    }
                }
                DelegateItem::State {
                    res_name,
                    state_name,
                    loc,
                } => {
                    if let Some(problem) = state_delegation_problem(spec, d.from_layer, tidx, res_name, state_name) {
                        errors.push(format!("{}: {}", names.at(*loc), problem));
                    }
                }
            }
        }
    }

    // 5. Apply `refine resource` in chain order (root -> target) and verify every new state
    //    is mapped to a parent state.
    let refines_res = std::mem::take(&mut spec.refine_resources);
    for &lidx in &chain {
        for rr in refines_res.iter().filter(|r| r.layer_idx == lidx) {
            apply_refine_resource(&names, spec, lidx, rr, &mut errors);
        }
    }

    // 6. Apply `refine action` in chain order (root -> target).
    let refines_act = std::mem::take(&mut spec.refine_actions);
    for &lidx in &chain {
        for ra in refines_act.iter().filter(|a| a.layer_idx == lidx) {
            // Only declarations of this layer or an ancestor can be refined; a descendant's
            // declaration is not part of this layer's view.
            let Some(aidx) = spec
                .actions
                .iter()
                .position(|a| a.name == ra.name && is_ancestor_or_same(&spec.layers, lidx, a.layer_idx))
            else {
                errors.push(format!(
                    "{}: refine error: unknown action '{}' (not declared in layer '{}' or an ancestor)",
                    names.at(ra.loc),
                    ra.name,
                    spec.layers[lidx].name
                ));
                continue;
            };
            spec.actions[aidx].refined_at.push(ra.loc);
            let owner = format!("refine action '{}'", ra.name);
            check_duplicate_branches(&names, &owner, &ra.branches, &mut errors);
            check_fault_list(&names, &owner, ra.loc, &ra.declared_faults, &mut errors);
            if ra.idempotent {
                spec.actions[aidx].idempotent = true;
            }
            if let Some(ref k) = ra.idempotency_key {
                spec.actions[aidx].idempotency_key = Some(k.clone());
            }
            if let Some(ref dl) = ra.distributed_lock {
                spec.actions[aidx].distributed_lock = Some(dl.clone());
            }
            if ra.best_effort {
                spec.actions[aidx].best_effort = true;
            }
            if let Some(t) = ra.timeout_ms {
                spec.actions[aidx].timeout_ms = Some(t);
            }
            for f in &ra.declared_faults {
                if !spec.actions[aidx].declared_faults.contains(f) {
                    spec.actions[aidx].declared_faults.push(f.clone());
                }
            }
            for c in &ra.calls {
                if !spec.actions[aidx].calls.contains(c) {
                    spec.actions[aidx].calls.push(c.clone());
                }
            }
            for br in &ra.branches {
                // If an earlier branch has the exact same (category, subcode), refine/replace it in place.
                if let Some(pos) = spec.actions[aidx]
                    .branches
                    .iter()
                    .position(|eb| eb.category == br.category && eb.subcode == br.subcode)
                {
                    spec.actions[aidx].branches[pos] = br.clone();
                } else {
                    // Insert new error/fault branches before `on Ok` so `on Ok` remains last.
                    let insert_pos = spec.actions[aidx]
                        .branches
                        .iter()
                        .position(|eb| eb.category == ErrorCategory::Ok)
                        .unwrap_or(spec.actions[aidx].branches.len());
                    spec.actions[aidx].branches.insert(insert_pos, br.clone());
                }
            }
        }
    }

    // 7. Filter spec declarations to only those visible in `chain` (root -> target_idx).
    spec.resources.retain(|r| in_chain(r.layer_idx));
    spec.rules.retain(|r| in_chain(r.layer_idx));
    spec.liveness.retain(|lv| in_chain(lv.layer_idx));
    spec.permissions.retain(|p| in_chain(p.layer_idx));
    spec.actions.retain(|a| in_chain(a.layer_idx));
    spec.events.retain(|e| in_chain(e.layer_idx));
    spec.relations.retain(|r| in_chain(r.layer_idx));
    spec.groups.retain(|g| in_chain(g.layer_idx));
    canonicalize_view_references(&names, spec, &mut errors);
    assign_qualified_owners(&names, spec, &chain, &mut errors);
    retain_visible_systems(spec, &chain);

    // 8. Compute `required_faults` for each action in `target_idx`.
    //    - Bottom layer: all faults explicitly declared via `faults { ... }` on this action
    //      by the chain. Faults a sibling branch delegates to an ancestor are not raised in
    //      this view, so the ancestor's handlers for them are never required here.
    //    - Upper layer: ONLY the faults delegated into `chain` (or handled in `chain`).
    for act in &mut spec.actions {
        let (delegated_faults, delegated_at) = faults_delegated_into_chain(&spec.delegates, &chain, &act.name);
        act.delegated_faults = delegated_faults;
        act.refined_at.extend(delegated_at);
        if is_bottom_layer {
            act.required_faults = act.declared_faults.clone();
        } else {
            let mut req = act.delegated_faults.clone();
            for br in &act.branches {
                if let Some(fname) = br.category.fault_name() {
                    if !req.iter().any(|x| x == fname) {
                        req.push(fname.to_string());
                    }
                }
            }
            act.required_faults = req;
        }
    }

    if errors.is_empty() {
        Ok(target_idx)
    } else {
        Err(errors)
    }
}

/// Gives every action and event its fully qualified name: `action F` after `system Pay` is
/// `Pay.F`, the same item as `action Pay.F`. Every later stage (duplicate checks, lookups,
/// refinement, delegation, messages) sees only this canonical name; references to it are
/// rewritten to it by `canonicalize_layer_references` / `canonicalize_view_references`.
/// Done here rather than in the parser so the stored (DB) copy keeps the spelling written.
fn canonicalize_declared_names(spec: &mut Spec) {
    let systems = &spec.systems;
    let qualify = |name: &mut String, system_idx: Option<usize>| {
        if let (false, Some(system)) = (name.contains('.'), system_idx.and_then(|i| systems.get(i))) {
            *name = format!("{}.{}", system.name, name);
        }
    };
    for a in &mut spec.actions {
        qualify(&mut a.name, a.system_idx);
    }
    for e in &mut spec.events {
        qualify(&mut e.name, e.system_idx);
    }
}

/// What a reference to an action or event (`call F`, `refine action F`, `delegate ... { event
/// E }`) names, among the declarations visible to it.
enum MemberRef {
    /// The canonical (system-qualified, see `Parser::parse_declared_member_name`) name.
    Resolved(String),
    /// Nothing visible has that name; left as written for the "unknown ..." error.
    Unknown,
    /// Several systems declare that local name; the reference must be qualified.
    Ambiguous(Vec<String>),
}

/// Resolves the reference `name`, written in a declaration of system `referrer_system` (if
/// any), against the canonical names `declared`:
/// 1. a declaration with exactly that name (`Pay.F`, or an unowned `F`);
/// 2. for an unqualified `F` written in a declaration of system `S`: `S.F`;
/// 3. for an unqualified `F`: the only declaration whose local name is `F`, whichever system
///    owns it (so `call F` reaches `action F` declared after `system Pay`, now `Pay.F`).
fn resolve_member_reference<'d>(
    name: &str,
    referrer_system: Option<&str>,
    declared: impl Iterator<Item = &'d str> + Clone,
) -> MemberRef {
    if declared.clone().any(|d| d == name) {
        return MemberRef::Resolved(name.to_string());
    }
    if name.contains('.') {
        return MemberRef::Unknown;
    }
    if let Some(system) = referrer_system {
        let own = format!("{}.{}", system, name);
        if declared.clone().any(|d| d == own) {
            return MemberRef::Resolved(own);
        }
    }
    let mut same_local: Vec<String> = declared
        .filter(|d| d.rsplit_once('.').is_some_and(|(_, local)| local == name))
        .map(str::to_string)
        .collect();
    same_local.dedup();
    match same_local.len() {
        0 => MemberRef::Unknown,
        1 => MemberRef::Resolved(same_local.remove(0)),
        _ => MemberRef::Ambiguous(same_local),
    }
}

/// The system part of a canonical member name (`Pay` for `Pay.F`).
fn system_of(member_name: &str) -> Option<&str> {
    member_name.split_once('.').map(|(system, _)| system)
}

/// Rewrites the reference `name` to the canonical name it resolves to; reports an ambiguous one.
fn canonicalize_reference<'d>(
    names: &SourceNames,
    what: &str,
    name: &mut String,
    referrer_system: Option<&str>,
    declared: impl Iterator<Item = &'d str> + Clone,
    loc: SrcLoc,
    errors: &mut Vec<String>,
) {
    match resolve_member_reference(name, referrer_system, declared) {
        MemberRef::Resolved(canonical) => *name = canonical,
        MemberRef::Unknown => {}
        MemberRef::Ambiguous(candidates) => {
            let error = format!(
                "{}: semantic error: ambiguous {} '{}': it could be {}; qualify it with its system",
                names.at(loc),
                what,
                name,
                candidates.iter().map(|c| format!("'{}'", c)).collect::<Vec<_>>().join(" or ")
            );
            if !errors.contains(&error) {
                errors.push(error);
            }
        }
    }
}

/// Canonicalizes the references that are resolved per layer, before the view is composed:
/// `refine action` targets and `delegate` items, each against the actions and events of its
/// own layer and that layer's ancestors.
fn canonicalize_layer_references(names: &SourceNames, spec: &mut Spec, errors: &mut Vec<String>) {
    let layers = &spec.layers;
    let actions_visible_from = |lidx: usize| {
        spec.actions
            .iter()
            .filter(move |a| is_ancestor_or_same(layers, lidx, a.layer_idx))
            .map(|a| a.name.as_str())
    };
    let events_visible_from = |lidx: usize| {
        spec.events
            .iter()
            .filter(move |e| is_ancestor_or_same(layers, lidx, e.layer_idx))
            .map(|e| e.name.as_str())
    };
    for ra in &mut spec.refine_actions {
        let declared = actions_visible_from(ra.layer_idx);
        canonicalize_reference(names, "action", &mut ra.name, None, declared, ra.loc, errors);
    }
    for d in &mut spec.delegates {
        for item in &mut d.items {
            match item {
                DelegateItem::ActionCategories { action_name, loc, .. } => {
                    let declared = actions_visible_from(d.from_layer);
                    canonicalize_reference(names, "action", action_name, None, declared, *loc, errors);
                }
                DelegateItem::Event { event_name, loc } => {
                    let declared = events_visible_from(d.from_layer);
                    canonicalize_reference(names, "event", event_name, None, declared, *loc, errors);
                }
                DelegateItem::State { .. } => {}
            }
        }
    }
}

/// The canonical action and event names of a composed view, which flow references resolve to.
struct ViewMembers {
    actions: Vec<String>,
    events: Vec<String>,
}

impl ViewMembers {
    fn action(&self, names: &SourceNames, callee: &mut String, system: Option<&str>, loc: SrcLoc, errors: &mut Vec<String>) {
        let declared = self.actions.iter().map(String::as_str);
        canonicalize_reference(names, "action", callee, system, declared, loc, errors);
    }

    fn event(&self, names: &SourceNames, event: &mut String, system: Option<&str>, loc: SrcLoc, errors: &mut Vec<String>) {
        let declared = self.events.iter().map(String::as_str);
        canonicalize_reference(names, "event", event, system, declared, loc, errors);
    }

    /// The `call`/`spawn` statements of one flow body, written in a declaration of `system`.
    fn flow_body(&self, names: &SourceNames, body: &mut [Stmt], system: Option<&str>, errors: &mut Vec<String>) {
        for_each_stmt_mut(body, &mut |stmt| match &mut stmt.kind {
            StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                self.action(names, callee, system, stmt.loc, errors)
            }
            StmtKind::Spawn { event_name, .. } => self.event(names, event_name, system, stmt.loc, errors),
            _ => {}
        });
    }
}

/// Canonicalizes the references inside the composed view (only its declarations are left):
/// permission targets, header `calls`/`spawns` lists and `call`/`spawn` statements. A
/// reference written inside a declaration of system `S` prefers `S`'s own member.
fn canonicalize_view_references(names: &SourceNames, spec: &mut Spec, errors: &mut Vec<String>) {
    let members = ViewMembers {
        actions: spec.actions.iter().map(|a| a.name.clone()).collect(),
        events: spec.events.iter().map(|e| e.name.clone()).collect(),
    };
    for p in &mut spec.permissions {
        members.action(names, &mut p.action_name, None, p.loc, errors);
    }
    for act in &mut spec.actions {
        let system = system_of(&act.name);
        for callee in &mut act.calls {
            members.action(names, callee, system, act.loc, errors);
        }
        for br in &mut act.branches {
            for event in &mut br.spawns {
                members.event(names, event, system, br.loc, errors);
            }
            members.flow_body(names, &mut br.body, system, errors);
        }
    }
    for ev in &mut spec.events {
        let system = system_of(&ev.name);
        for callee in &mut ev.calls {
            members.action(names, callee, system, ev.loc, errors);
        }
        for h in &mut ev.handlers {
            for callee in &mut h.calls {
                members.action(names, callee, system, h.loc, errors);
            }
            for event in &mut h.spawns {
                members.event(names, event, system, h.loc, errors);
            }
            members.flow_body(names, &mut h.body, system, errors);
        }
    }
}

/// Calls `f` on every statement of `body`, including those nested in `if`, `tx` and `for`.
fn for_each_stmt_mut(body: &mut [Stmt], f: &mut dyn FnMut(&mut Stmt)) {
    for stmt in body {
        f(stmt);
        match &mut stmt.kind {
            StmtKind::If { then_body, else_body, .. } => {
                for_each_stmt_mut(then_body, f);
                for_each_stmt_mut(else_body, f);
            }
            StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => for_each_stmt_mut(body, f),
            _ => {}
        }
    }
}

/// A delegated fault must be one the delegating layer can raise: declared with `faults { ... }`
/// on the action (or a `refine action`) by that layer or an ancestor. Otherwise an ancestor's
/// handler for a fault nobody raises would be accepted, and a typo would go unnoticed.
fn check_delegated_faults_declared(names: &SourceNames, spec: &Spec, d: &DelegateDecl, errors: &mut Vec<String>) {
    let in_delegating_chain = |lidx: usize| is_ancestor_or_same(&spec.layers, d.from_layer, lidx);
    for item in &d.items {
        let DelegateItem::ActionCategories { action_name, categories, loc } = item else {
            continue;
        };
        for fault in categories.iter().filter_map(|c| c.fault_name()) {
            let declared_by_action = spec.actions.iter().any(|a| {
                &a.name == action_name && in_delegating_chain(a.layer_idx) && a.declared_faults.iter().any(|f| f == fault)
            });
            let declared_by_refinement = spec.refine_actions.iter().any(|ra| {
                &ra.name == action_name && in_delegating_chain(ra.layer_idx) && ra.declared_faults.iter().any(|f| f == fault)
            });
            if !declared_by_action && !declared_by_refinement {
                errors.push(format!(
                    "{}: delegation error: layer '{}' delegates fault '{}' of action '{}', but neither '{}' nor its ancestors declare it (add `faults {{ {} }}` to the action or a `refine action {}`)",
                    names.at(*loc),
                    spec.layers[d.from_layer].name,
                    fault,
                    action_name,
                    spec.layers[d.from_layer].name,
                    fault,
                    action_name
                ));
            }
        }
    }
}

/// Fault names that any layer (in this chain or not) delegates for `action_name` to a layer
/// of `chain`, and where those delegations are.
fn faults_delegated_into_chain(delegates: &[DelegateDecl], chain: &[usize], action_name: &str) -> (Vec<String>, Vec<SrcLoc>) {
    let mut faults: Vec<String> = Vec::new();
    let mut delegated_at: Vec<SrcLoc> = Vec::new();
    for d in delegates {
        if !d.target_layer_idx.is_some_and(|t| chain.contains(&t)) {
            continue;
        }
        for item in &d.items {
            let DelegateItem::ActionCategories { action_name: name, categories, loc } = item else {
                continue;
            };
            if name != action_name {
                continue;
            }
            delegated_at.push(*loc);
            for fname in categories.iter().filter_map(|c| c.fault_name()) {
                if !faults.iter().any(|f| f == fname) {
                    faults.push(fname.to_string());
                }
            }
        }
    }
    (faults, delegated_at)
}

/// Declarations outside any `layer` line live in the implicit `default` root layer. When the
/// spec also declares real layers, that root is never part of a verified chain, so the
/// declarations would silently go unverified; make that an error instead.
fn check_no_implicit_layer_among_explicit(names: &SourceNames, spec: &Spec, errors: &mut Vec<String>) {
    if spec.layers.len() < 2 {
        return;
    }
    if let Some(implicit) = spec.layers.iter().find(|l| l.is_implicit) {
        errors.push(format!(
            "{}: layer error: declaration outside any `layer` in a spec that declares layers; add a `layer` line before it",
            names.at(implicit.loc)
        ));
    }
}

fn link_layer_parents(names: &SourceNames, spec: &mut Spec, errors: &mut Vec<String>) {
    for i in 0..spec.layers.len() {
        let Some(pname) = spec.layers[i].parent_name.clone() else {
            continue;
        };
        match spec.layers.iter().position(|l| l.name == pname) {
            Some(pidx) => spec.layers[i].parent_idx = Some(pidx),
            None => errors.push(format!(
                "{}: layer error: unknown parent layer '{}'",
                names.at(spec.layers[i].loc),
                pname
            )),
        }
    }
}

fn check_refinement_cycles(names: &SourceNames, spec: &Spec, errors: &mut Vec<String>) {
    let n_layers = spec.layers.len();
    for i in 0..n_layers {
        let mut cur = spec.layers[i].parent_idx;
        // An acyclic parent chain has fewer than `n_layers` steps.
        for _ in 0..n_layers {
            let Some(p) = cur else { break };
            if p == i {
                errors.push(format!(
                    "{}: layer error: refinement cycle involving layer '{}'",
                    names.at(spec.layers[i].loc),
                    spec.layers[i].name
                ));
                break;
            }
            cur = spec.layers[p].parent_idx;
        }
    }
}

/// Applies one `refine resource` block of layer `lidx`: adds its states (each mapped to a
/// state of an ancestor layer), fields and indexes to the resource it refines.
fn apply_refine_resource(
    names: &SourceNames,
    spec: &mut Spec,
    lidx: usize,
    rr: &RefineResourceDecl,
    errors: &mut Vec<String>,
) {
    let Some(ridx) = spec
        .resources
        .iter()
        .position(|r| r.name == rr.name && is_ancestor_or_same(&spec.layers, lidx, r.layer_idx))
    else {
        errors.push(format!(
            "{}: refine error: unknown resource '{}' (not declared in layer '{}' or an ancestor)",
            names.at(rr.loc),
            rr.name,
            spec.layers[lidx].name
        ));
        return;
    };
    check_map_entries(names, &spec.resources[ridx], rr, errors);
    spec.resources[ridx].refined_at.push(rr.loc);

    // A resource declared in this very layer has no parent version, so its extra states
    // need no map: they are plain states of this layer, like those in the declaration.
    let declared_here = spec.resources[ridx].layer_idx == lidx;
    if declared_here {
        if let Some(entry) = rr.state_maps.first() {
            errors.push(format!(
                "{}: refine error: `map {}` has no parent state to map to: '{}' is declared in this layer ('{}')",
                names.at(entry.loc),
                entry.child_state,
                rr.name,
                spec.layers[lidx].name
            ));
        }
    }

    for st_name in &rr.added_states {
        if spec.resources[ridx].states.contains(st_name) {
            continue;
        }
        let mapped_parent_idx = if declared_here {
            None
        } else {
            resolve_state_map(names, spec, lidx, ridx, rr, st_name, errors)
        };
        let resource = &mut spec.resources[ridx];
        resource.states.push(st_name.clone());
        resource.state_layer.push(lidx);
        resource.state_parent_map.push(mapped_parent_idx);
    }

    for f in &rr.added_fields {
        match spec.resources[ridx].fields.iter_mut().find(|ef| ef.name == f.name) {
            None => spec.resources[ridx].fields.push(f.clone()),
            // Re-listing a field with its existing type is harmless; a different type would
            // otherwise be dropped silently and the layer's flows checked against the old one.
            Some(existing) if existing.ty != f.ty => errors.push(format!(
                "{}: refine error: field '{}.{}' is already declared with a different type",
                names.at(f.loc),
                rr.name,
                f.name
            )),
            // Marking a field `pii` tightens it for this layer's view (and its descendants'),
            // e.g. once engineering knows the value is an email address. A refinement that
            // omits `pii` keeps the marking: lower layers can never loosen it.
            Some(existing) => existing.is_pii |= f.is_pii,
        }
    }
    for ix in &rr.added_indexes {
        spec.resources[ridx].indexes.push(ix.clone());
    }
}

/// Finds the parent state a new state `st_name` of a refined resource maps to. Map targets
/// must be states of an ancestor layer, never states added by this layer (including those
/// from an earlier `refine` block of it).
fn resolve_state_map(
    names: &SourceNames,
    spec: &Spec,
    lidx: usize,
    ridx: usize,
    rr: &RefineResourceDecl,
    st_name: &str,
    errors: &mut Vec<String>,
) -> Option<usize> {
    let Some(entry) = rr.state_maps.iter().find(|m| m.child_state == st_name) else {
        // Delegating a new state upward cannot work: the ancestor would have to declare it,
        // and then it would not be new here. So every new state needs a map.
        errors.push(format!(
            "{}: UNMAPPED_REFINEMENT_STATE: state '{}.{}' added in layer '{}' must `map {} -> <parent_state>` to a state of an ancestor layer",
            names.at(rr.loc),
            rr.name,
            st_name,
            spec.layers[lidx].name,
            st_name
        ));
        return None;
    };
    let resource = &spec.resources[ridx];
    let parent_state_idx = resource
        .states
        .iter()
        .zip(&resource.state_layer)
        .position(|(s, &layer)| s == &entry.parent_state && layer != lidx);
    if parent_state_idx.is_none() {
        errors.push(format!(
            "{}: refine error: map target '{}' is not a state of '{}' in a parent layer of '{}'",
            names.at(entry.loc),
            entry.parent_state,
            rr.name,
            spec.layers[lidx].name
        ));
    }
    parent_state_idx
}

/// Rejects `map` entries that would otherwise be ignored silently: a state mapped twice,
/// a map for a state the refinement does not list, or for a listed state that already
/// exists (it is not new, so it keeps its original meaning).
fn check_map_entries(names: &SourceNames, resource: &ResourceDecl, rr: &RefineResourceDecl, errors: &mut Vec<String>) {
    check_map_sources(names, rr, errors);
    for (i, entry) in rr.state_maps.iter().enumerate() {
        if rr.state_maps[..i].iter().any(|m| m.child_state == entry.child_state) {
            errors.push(format!(
                "{}: refine error: state '{}' is mapped more than once in `refine resource {}`",
                names.at(entry.loc),
                entry.child_state,
                rr.name
            ));
        } else if resource.states.contains(&entry.child_state) {
            errors.push(format!(
                "{}: refine error: `map {}`: '{}.{}' already exists, so it is not a new state to map",
                names.at(entry.loc),
                entry.child_state,
                rr.name,
                entry.child_state
            ));
        }
    }
}

/// Two `on` branches with the same category and subcode make one unreachable; in a
/// `refine action` only the last would survive.
pub fn check_duplicate_branches(names: &SourceNames, owner: &str, branches: &[Branch], errors: &mut Vec<String>) {
    for (i, br) in branches.iter().enumerate() {
        let duplicate = branches[..i]
            .iter()
            .any(|eb| eb.category == br.category && eb.subcode == br.subcode);
        if duplicate {
            let subcode = br.subcode.as_ref().map(|s| format!("(\"{}\")", s)).unwrap_or_default();
            errors.push(format!(
                "{}: duplicate branch `on {}{}` in {}",
                names.at(br.loc),
                br.category.as_str(),
                subcode,
                owner
            ));
        }
    }
}

/// A declared fault must be a new name: one spelled like a built-in category (`Timeout`)
/// could never get its own `on` branch, since `on Timeout` means the built-in outcome, so
/// it would stay unhandled forever. A repeated name is a typo or a merge leftover.
/// Fault names carry no individual location; errors point at the declaring action.
pub fn check_fault_list(names: &SourceNames, owner: &str, loc: SrcLoc, faults: &[String], errors: &mut Vec<String>) {
    for (i, fault) in faults.iter().enumerate() {
        if ErrorCategory::from_name(fault).fault_name().is_none() {
            errors.push(format!(
                "{}: semantic error: {} declares fault '{}', which is a built-in outcome category; give the fault its own name",
                names.at(loc),
                owner,
                fault
            ));
        } else if faults[..i].contains(fault) {
            errors.push(format!(
                "{}: semantic error: duplicate fault '{}' in {}",
                names.at(loc),
                fault,
                owner
            ));
        }
    }
}

/// Every `map X -> Y` must name a state this refinement adds; otherwise it is a typo
/// that would be silently ignored.
fn check_map_sources(names: &SourceNames, rr: &RefineResourceDecl, errors: &mut Vec<String>) {
    for entry in &rr.state_maps {
        if !rr.added_states.contains(&entry.child_state) {
            errors.push(format!(
                "{}: refine error: `map {}` names a state that this `refine resource {}` does not add",
                names.at(entry.loc),
                entry.child_state,
                rr.name
            ));
        }
    }
}

/// An action or event named `Sys.Name` belongs to system `Sys`, whatever `system` line
/// precedes it; only unqualified names take the owner from the preceding `system` line.
fn assign_qualified_owners(names: &SourceNames, spec: &mut Spec, chain: &[usize], errors: &mut Vec<String>) {
    let systems = &spec.systems;
    let owner_of = |decl_name: &str, loc: SrcLoc, errors: &mut Vec<String>| -> Option<Option<usize>> {
        let (sys_name, _) = decl_name.split_once('.')?;
        let found = systems
            .iter()
            .position(|s| s.name == sys_name && chain.contains(&s.layer_idx));
        if found.is_none() {
            errors.push(format!(
                "{}: unknown system '{}' in '{}' (declare `system {}` in this layer or an ancestor)",
                names.at(loc),
                sys_name,
                decl_name,
                sys_name
            ));
        }
        Some(found)
    };
    let mut action_owners = Vec::new();
    for a in &spec.actions {
        action_owners.push(owner_of(&a.name, a.loc, errors));
    }
    let mut event_owners = Vec::new();
    for e in &spec.events {
        event_owners.push(owner_of(&e.name, e.loc, errors));
    }
    for (a, owner) in spec.actions.iter_mut().zip(action_owners) {
        if let Some(sidx) = owner {
            a.system_idx = sidx;
        }
    }
    for (e, owner) in spec.events.iter_mut().zip(event_owners) {
        if let Some(sidx) = owner {
            e.system_idx = sidx;
        }
    }
}

/// Keeps the per-layer system entries declared in the active chain, merges entries with the
/// same name into one actor whose groups are the union of the visible memberships, and
/// remaps the `system_idx` references. Every visible action/event is owned by a system of
/// the chain: a `system` line only applies within its own layer, and qualified names are
/// resolved against the chain only (`assign_qualified_owners`).
fn retain_visible_systems(spec: &mut Spec, chain: &[usize]) {
    let keep: Vec<bool> = spec.systems.iter().map(|s| chain.contains(&s.layer_idx)).collect();

    let old_systems = std::mem::take(&mut spec.systems);
    let mut new_index = vec![None; old_systems.len()];
    for (old, sys) in old_systems.into_iter().enumerate() {
        if !keep[old] {
            continue;
        }
        match spec.systems.iter().position(|s| s.name == sys.name) {
            Some(merged) => {
                for g in sys.groups {
                    if !spec.systems[merged].groups.contains(&g) {
                        spec.systems[merged].groups.push(g);
                    }
                }
                new_index[old] = Some(merged);
            }
            None => {
                new_index[old] = Some(spec.systems.len());
                spec.systems.push(sys);
            }
        }
    }
    for a in &mut spec.actions {
        a.system_idx = a.system_idx.and_then(|s| new_index[s]);
    }
    for e in &mut spec.events {
        e.system_idx = e.system_idx.and_then(|s| new_index[s]);
    }
}

/// Layers that no other layer refines, in declaration order.
fn leaf_layer_indices(layers: &[LayerDecl]) -> Vec<usize> {
    (0..layers.len())
        .filter(|&i| !layers.iter().any(|l| l.parent_name.as_deref() == Some(layers[i].name.as_str())))
        .collect()
}

/// Names of the leaf layers of a parsed (not yet resolved) spec. Every layer is an ancestor
/// of some leaf, so verifying each leaf view checks every layer's declarations. A spec
/// without `layer` lines has no names here and is verified as one view.
pub fn leaf_layer_names(spec: &Spec) -> Vec<String> {
    leaf_layer_indices(&spec.layers)
        .into_iter()
        .map(|i| spec.layers[i].name.clone())
        .collect()
}

fn is_ancestor_or_same(layers: &[LayerDecl], mut child: usize, target: usize) -> bool {
    let mut steps = 0;
    loop {
        if child == target {
            return true;
        }
        match layers[child].parent_idx {
            Some(p) => child = p,
            None => return false,
        }
        steps += 1;
        if steps > layers.len() {
            return false;
        }
    }
}

fn layer_or_ancestor_handles_action_cat(
    spec: &Spec,
    layer_idx: usize,
    action_name: &str,
    cat: &ErrorCategory,
) -> bool {
    // Check base actions declared at `layer_idx` or an ancestor
    for a in &spec.actions {
        if a.name == action_name && is_ancestor_or_same(&spec.layers, layer_idx, a.layer_idx) {
            if a.branches.iter().any(|b| &b.category == cat) {
                return true;
            }
        }
    }
    // Check refine actions at `layer_idx` or an ancestor
    for ra in &spec.refine_actions {
        if ra.name == action_name && is_ancestor_or_same(&spec.layers, layer_idx, ra.layer_idx) {
            if ra.branches.iter().any(|b| &b.category == cat) {
                return true;
            }
        }
    }
    false
}

fn layer_or_ancestor_handles_event(spec: &Spec, layer_idx: usize, event_name: &str) -> bool {
    spec.events.iter().any(|e| {
        e.name == event_name && is_ancestor_or_same(&spec.layers, layer_idx, e.layer_idx)
    })
}

/// Why delegating state `res_name.state_name` from layer `from` to its ancestor `target`
/// fails, if it does. A state a lower layer adds through `refine resource` is never declared
/// in the target, and does not need delegating: its `map Child -> Parent` already tells the
/// ancestor which of its own states the row is in.
fn state_delegation_problem(
    spec: &Spec,
    from: usize,
    target: usize,
    res_name: &str,
    state_name: &str,
) -> Option<String> {
    if layer_or_ancestor_has_state(spec, target, res_name, state_name) {
        return None;
    }
    let (from_name, target_name) = (&spec.layers[from].name, &spec.layers[target].name);
    let resource_visible = spec
        .resources
        .iter()
        .any(|r| r.name == res_name && is_ancestor_or_same(&spec.layers, from, r.layer_idx));
    if !resource_visible {
        return Some(format!(
            "delegation error: unknown resource '{}' in `state {}.{}` (not declared in '{}' or its ancestors)",
            res_name, res_name, state_name, from_name
        ));
    }
    let adding_refinement = spec.refine_resources.iter().find(|rr| {
        rr.name == res_name
            && is_ancestor_or_same(&spec.layers, from, rr.layer_idx)
            && rr.added_states.iter().any(|s| s == state_name)
    });
    if let Some(rr) = adding_refinement {
        let mapping = rr
            .state_maps
            .iter()
            .find(|m| m.child_state == state_name)
            .map_or(String::new(), |m| format!(" (mapped to {})", m.parent_state));
        return Some(format!(
            "delegation error: '{}' is added by layer '{}'{}; state delegation is unnecessary, remove it (the `map` tells '{}' which of its states the row is in)",
            state_name, spec.layers[rr.layer_idx].name, mapping, target_name
        ));
    }
    Some(format!(
        "UNHANDLED_DELEGATION: state '{}.{}' was delegated from '{}' to '{}' but is not declared in '{}' or its ancestors",
        res_name, state_name, from_name, target_name, target_name
    ))
}

fn layer_or_ancestor_has_state(
    spec: &Spec,
    layer_idx: usize,
    res_name: &str,
    state_name: &str,
) -> bool {
    for r in &spec.resources {
        if r.name == res_name && is_ancestor_or_same(&spec.layers, layer_idx, r.layer_idx) {
            if r.states.iter().any(|s| s == state_name) {
                return true;
            }
        }
    }
    for rr in &spec.refine_resources {
        if rr.name == res_name && is_ancestor_or_same(&spec.layers, layer_idx, rr.layer_idx) {
            if rr.added_states.iter().any(|s| s == state_name) {
                return true;
            }
        }
    }
    false
}
