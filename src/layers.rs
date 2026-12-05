use crate::ast::*;
use std::collections::{HashMap, HashSet};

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
    //    Valid targets outside `chain` still record `target_layer_idx` so `delegated_faults`
    //    recognizes ancestor handlers added for a sibling leaf, while errors are reported only
    //    for delegations written in `chain`.
    for d in &mut spec.delegates {
        let Some(tidx) = spec.layers.iter().position(|l| l.name == d.target_layer_name) else {
            if in_chain(d.from_layer) {
                errors.push(format!(
                    "{}: delegation error: unknown target layer '{}'",
                    names.at(d.loc),
                    d.target_layer_name
                ));
            }
            continue;
        };
        if tidx == d.from_layer || !is_ancestor_or_same(&spec.layers, d.from_layer, tidx) {
            if in_chain(d.from_layer) {
                errors.push(format!(
                    "{}: delegation error: layer '{}' can only delegate to an ancestor layer, but '{}' is not one",
                    names.at(d.loc),
                    spec.layers[d.from_layer].name,
                    d.target_layer_name
                ));
            }
            continue;
        }
        d.target_layer_idx = Some(tidx);
    }
    let layer_tree = LayerTree::new(&spec.layers);
    let members = LayerMembers::new(spec, &layer_tree);
    canonicalize_layer_references(&names, spec, &members, &chain, &mut errors);
    canonicalize_flow_references(&names, spec, &members, &chain, &mut errors);
    check_references_visible_to_writer(&names, spec, &layer_tree, &chain, &mut errors);
    spec.member_layers = member_layers(spec, &layer_tree);
    check_index_columns_visible_to_writer(&names, spec, &chain, &mut errors);
    // Built after canonicalization, so every declaration and reference has its final name.
    let declarations = DeclarationIndex::new(spec);
    for d in spec.delegates.iter().filter(|d| in_chain(d.from_layer) && d.target_layer_idx.is_some()) {
        check_delegated_faults_declared(&names, spec, &layer_tree, &declarations, d, &mut errors);
    }

    // 4. Validate delegation completeness for every delegation written in the active `chain`.
    for d in &spec.delegates {
        if !in_chain(d.from_layer) {
            continue;
        }
        let Some(tidx) = d.target_layer_idx else {
            continue;
        };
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
                            &layer_tree,
                            &declarations,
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
                    let handled = layer_or_ancestor_handles_event(spec, &layer_tree, &declarations, tidx, event_name);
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
    let refines_res_by_layer = positions_by_layer(spec.layers.len(), refines_res.iter().map(|rr| rr.layer_idx));
    for &lidx in &chain {
        for rr in refines_res_by_layer[lidx].iter().map(|&i| &refines_res[i]) {
            apply_refine_resource(&names, spec, lidx, rr, &mut errors);
        }
    }

    // 6. Apply `refine action` in chain order (root -> target).
    let mut refines_act = std::mem::take(&mut spec.refine_actions);
    let refines_act_by_layer = positions_by_layer(spec.layers.len(), refines_act.iter().map(|ra| ra.layer_idx));
    for &lidx in &chain {
        for &ra_idx in &refines_act_by_layer[lidx] {
            // Each refinement is applied at most once (its layer occurs once in the chain), so
            // its branches are moved into the action rather than cloned.
            let ra = &mut refines_act[ra_idx];
            // Only declarations of this layer or an ancestor can be refined; a descendant's
            // declaration is not part of this layer's view. (`spec.actions` keeps its order
            // until step 7, so the index built above still points at the right actions.)
            let Some(aidx) = declarations
                .actions
                .positions(&ra.name)
                .iter()
                .copied()
                .find(|&i| layer_tree.sees(lidx, spec.actions[i].layer_idx))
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
            if let Some(ref m) = ra.http_method {
                spec.actions[aidx].http_method = Some(m.clone());
            }
            if let Some(ref p) = ra.http_path {
                spec.actions[aidx].http_path = Some(p.clone());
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
            for br in std::mem::take(&mut ra.branches) {
                // If an earlier branch has the exact same (category, subcode), refine/replace it in place.
                if let Some(pos) = spec.actions[aidx]
                    .branches
                    .iter()
                    .position(|eb| eb.category == br.category && eb.subcode == br.subcode)
                {
                    spec.actions[aidx].branches[pos] = br;
                } else {
                    // Insert new error/fault branches before `on Ok` so `on Ok` remains last.
                    let insert_pos = spec.actions[aidx]
                        .branches
                        .iter()
                        .position(|eb| eb.category == ErrorCategory::Ok)
                        .unwrap_or(spec.actions[aidx].branches.len());
                    spec.actions[aidx].branches.insert(insert_pos, br);
                }
            }
        }
    }

    // 7. Filter spec declarations to only those visible in `chain` (root -> target_idx).
    spec.resources.retain(|r| in_chain(r.layer_idx));
    spec.rules.retain(|r| in_chain(r.layer_idx));
    spec.liveness.retain(|lv| in_chain(lv.layer_idx));
    spec.permissions.retain(|p| in_chain(p.layer_idx));
    spec.policies.retain(|p| in_chain(p.layer_idx));
    spec.actions.retain(|a| in_chain(a.layer_idx));
    spec.events.retain(|e| in_chain(e.layer_idx));
    spec.functions.retain(|f| in_chain(f.layer_idx));
    spec.relations.retain(|r| in_chain(r.layer_idx));
    spec.groups.retain(|g| in_chain(g.layer_idx));
    assign_qualified_owners(&names, spec, &chain, &mut errors);
    retain_visible_systems(spec, &chain);

    // 8. Compute `required_faults` for each action in `target_idx`.
    //    - Bottom layer: all faults explicitly declared via `faults { ... }` on this action
    //      by the chain. Faults a sibling branch delegates to an ancestor are not raised in
    //      this view, so the ancestor's handlers for them are never required here.
    //    - Upper layer: ONLY the faults delegated into `chain` (or handled in `chain`).
    let delegated_into_chain = faults_delegated_into_chain(&spec.delegates, &chain);
    for act in &mut spec.actions {
        let (delegated_faults, delegated_at) = delegated_into_chain.get(&act.name).cloned().unwrap_or_default();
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
    let qualify = |name: &mut String, distributed_lock: &mut Option<String>, system_idx: Option<usize>| {
        if let (false, Some(system)) = (name.contains('.'), system_idx.and_then(|i| systems.get(i))) {
            let prev_self_lock = format!("self:{}", name);
            *name = format!("{}.{}", system.name, name);
            if distributed_lock.as_deref() == Some(prev_self_lock.as_str()) {
                *distributed_lock = Some(format!("self:{}", name));
            }
        }
    };
    for a in &mut spec.actions {
        qualify(&mut a.name, &mut a.distributed_lock, a.system_idx);
    }
    for e in &mut spec.events {
        qualify(&mut e.name, &mut e.distributed_lock, e.system_idx);
    }
}

/// What a reference to an action or event (`call F`, `refine action F`, `delegate ... { event
/// E }`) names, among the declarations visible to it.
enum MemberRef {
    /// The reference is spelled as the canonical name already.
    AlreadyCanonical,
    /// The canonical (system-qualified, see `Parser::parse_declared_member_name`) name.
    Resolved(String),
    /// Nothing visible has that name; left as written for the "unknown ..." error.
    Unknown,
    /// Several systems declare that local name; the reference must be qualified.
    Ambiguous(Vec<String>),
}

/// Answers "does layer `viewer` see the declarations of layer `declared_in`" (is
/// `declared_in` the same layer or an ancestor) in constant time, from the entry and exit
/// order of a depth-first walk of the layer tree: a layer's subtree is exactly the layers
/// entered between its own entry and exit. Resolution asks this for every reference, so
/// walking the parent chain each time made it quadratic in the depth of the layer stack.
struct LayerTree {
    entered: Vec<usize>,
    exited: Vec<usize>,
}

impl LayerTree {
    /// `layers` must have resolved, acyclic parent links.
    fn new(layers: &[LayerDecl]) -> Self {
        let mut children: Vec<Vec<usize>> = vec![Vec::new(); layers.len()];
        let mut roots = Vec::new();
        for (lidx, layer) in layers.iter().enumerate() {
            match layer.parent_idx {
                Some(parent) => children[parent].push(lidx),
                None => roots.push(lidx),
            }
        }
        let mut tree = LayerTree { entered: vec![0; layers.len()], exited: vec![0; layers.len()] };
        let mut clock = 0;
        // Iterative, so a deep stack of layers cannot overflow the call stack.
        let mut walk: Vec<(usize, bool)> = roots.into_iter().rev().map(|root| (root, false)).collect();
        while let Some((lidx, children_done)) = walk.pop() {
            clock += 1;
            if children_done {
                tree.exited[lidx] = clock;
                continue;
            }
            tree.entered[lidx] = clock;
            walk.push((lidx, true));
            walk.extend(children[lidx].iter().rev().map(|&child| (child, false)));
        }
        tree
    }

    fn sees(&self, viewer: usize, declared_in: usize) -> bool {
        self.entered[declared_in] <= self.entered[viewer] && self.exited[viewer] <= self.exited[declared_in]
    }
}

/// The canonical names of all actions (or events), each with the layers declaring it, so the
/// members one layer sees (its own and its ancestors') are found by hash lookup and a
/// `LayerTree` check, without building a name set per layer.
#[derive(Default)]
struct DeclaredMembers {
    layers_by_name: HashMap<String, Vec<usize>>,
    /// System-qualified names by their local part (`F` -> [(`Pay.F`, layer), (`Led.F`, layer)]),
    /// one entry per declaration, in declaration order.
    qualified_by_local_name: HashMap<String, Vec<(String, usize)>>,
}

impl DeclaredMembers {
    fn new<'d>(declared: impl Iterator<Item = (usize, &'d str)>) -> Self {
        let mut members = DeclaredMembers::default();
        for (lidx, name) in declared {
            members.layers_by_name.entry(name.to_string()).or_default().push(lidx);
            if let Some((_, local)) = name.rsplit_once('.') {
                members.qualified_by_local_name.entry(local.to_string()).or_default().push((name.to_string(), lidx));
            }
        }
        members
    }
}

/// The members of `members` that layer `layer` sees.
#[derive(Clone, Copy)]
struct VisibleMembers<'a> {
    members: &'a DeclaredMembers,
    tree: &'a LayerTree,
    layer: usize,
}

impl VisibleMembers<'_> {
    fn contains(&self, name: &str) -> bool {
        self.members
            .layers_by_name
            .get(name)
            .is_some_and(|declaring| declaring.iter().any(|&lidx| self.tree.sees(self.layer, lidx)))
    }

    /// The visible system-qualified names whose local part is `local`, each listed once, in
    /// declaration order.
    fn qualified_names(&self, local: &str) -> Vec<&str> {
        let mut found: Vec<&str> = Vec::new();
        for (name, lidx) in self.members.qualified_by_local_name.get(local).into_iter().flatten() {
            if self.tree.sees(self.layer, *lidx) && !found.contains(&name.as_str()) {
                found.push(name);
            }
        }
        found
    }
}

/// The actions and events each layer sees. A reference is resolved against the members of the
/// layer that wrote it, never against a composed view: a lower layer may add declarations, but
/// it must not change what a reference of an ancestor means (e.g. an unowned `F` added by a
/// leaf must not capture the base layer's `call F` that meant `Pay.F`).
struct LayerMembers<'t> {
    tree: &'t LayerTree,
    actions: DeclaredMembers,
    events: DeclaredMembers,
}

impl<'t> LayerMembers<'t> {
    fn new(spec: &Spec, tree: &'t LayerTree) -> Self {
        LayerMembers {
            tree,
            actions: DeclaredMembers::new(spec.actions.iter().map(|a| (a.layer_idx, a.name.as_str()))),
            events: DeclaredMembers::new(spec.events.iter().map(|e| (e.layer_idx, e.name.as_str()))),
        }
    }

    fn actions_of(&self, layer: usize) -> VisibleMembers<'_> {
        VisibleMembers { members: &self.actions, tree: self.tree, layer }
    }

    fn events_of(&self, layer: usize) -> VisibleMembers<'_> {
        VisibleMembers { members: &self.events, tree: self.tree, layer }
    }

    /// Resolves the flow references written in layer `lidx` by a declaration of `system`, in
    /// the view of layer `view_idx`.
    fn resolver<'a>(
        &'a self,
        names: &'a SourceNames,
        lidx: usize,
        view_idx: usize,
        system: Option<&'a str>,
    ) -> FlowReferenceResolver<'a> {
        FlowReferenceResolver {
            names,
            actions: self.actions_of(lidx),
            events: self.events_of(lidx),
            view_actions: self.actions_of(view_idx),
            view_events: self.events_of(view_idx),
            system,
        }
    }
}

/// Resolves the reference `name`, written in a declaration of system `referrer_system` (if
/// any), against the canonical names `visible`:
/// 1. a declaration with exactly that name (`Pay.F`, or an unowned `F`);
/// 2. for an unqualified `F` written in a declaration of system `S`: `S.F`;
/// 3. for an unqualified `F`: the only declaration whose local name is `F`, whichever system
///    owns it (so `call F` reaches `action F` declared after `system Pay`, now `Pay.F`).
fn resolve_member_reference(name: &str, referrer_system: Option<&str>, visible: VisibleMembers) -> MemberRef {
    if visible.contains(name) {
        return MemberRef::AlreadyCanonical;
    }
    if name.contains('.') {
        return MemberRef::Unknown;
    }
    if let Some(system) = referrer_system {
        let own = format!("{}.{}", system, name);
        if visible.contains(&own) {
            return MemberRef::Resolved(own);
        }
    }
    match visible.qualified_names(name).as_slice() {
        [] => MemberRef::Unknown,
        [only] => MemberRef::Resolved(only.to_string()),
        several => MemberRef::Ambiguous(several.iter().map(|c| c.to_string()).collect()),
    }
}

/// The system part of a canonical member name (`Pay` for `Pay.F`).
fn system_of(member_name: &str) -> Option<&str> {
    member_name.split_once('.').map(|(system, _)| system)
}

/// Rewrites the reference `name` to the canonical name it resolves to; reports an ambiguous one.
/// `view` is the whole verified view, when it can have declarations of layers below the
/// referrer's: a reference only such a declaration would match is an error rather than left
/// for later stages to match by name (it would mean different things in different leaves).
#[allow(clippy::too_many_arguments)]
fn canonicalize_reference(
    names: &SourceNames,
    what: &str,
    name: &mut String,
    referrer_system: Option<&str>,
    visible: VisibleMembers,
    view: Option<VisibleMembers>,
    loc: SrcLoc,
    errors: &mut Vec<String>,
) {
    match resolve_member_reference(name, referrer_system, visible) {
        MemberRef::AlreadyCanonical => {}
        MemberRef::Resolved(canonical) => *name = canonical,
        MemberRef::Unknown => {
            let declared_below = view.is_some_and(|view| {
                !matches!(resolve_member_reference(name, referrer_system, view), MemberRef::Unknown)
            });
            if declared_below {
                errors.push(format!(
                    "{}: semantic error: unknown {} '{}': only a lower layer declares it, and a layer can only refer to its own and its ancestors' declarations",
                    names.at(loc),
                    what,
                    name
                ));
            }
        }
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

/// Canonicalizes `refine action` targets and `delegate` items, each against the actions and
/// events of its own layer and that layer's ancestors (the declarations it may target).
/// Errors on items written outside `chain` (e.g. a sibling leaf) are suppressed so checking
/// `--layer <leaf>` only reports errors belonging to `<leaf>` and its ancestors.
fn canonicalize_layer_references(
    names: &SourceNames,
    spec: &mut Spec,
    members: &LayerMembers,
    chain: &[usize],
    errors: &mut Vec<String>,
) {
    let mut ignored = Vec::new();
    for ra in &mut spec.refine_actions {
        let prev_name = ra.name.clone();
        let visible = members.actions_of(ra.layer_idx);
        let sink = if chain.contains(&ra.layer_idx) { &mut *errors } else { &mut ignored };
        canonicalize_reference(names, "action", &mut ra.name, None, visible, None, ra.loc, sink);
        if ra.name != prev_name
            && ra.distributed_lock.as_deref() == Some(format!("self:{}", prev_name).as_str())
        {
            ra.distributed_lock = Some(format!("self:{}", ra.name));
        }
    }
    for d in &mut spec.delegates {
        let sink = if chain.contains(&d.from_layer) { &mut *errors } else { &mut ignored };
        for item in &mut d.items {
            match item {
                DelegateItem::ActionCategories { action_name, loc, .. } => {
                    let visible = members.actions_of(d.from_layer);
                    canonicalize_reference(names, "action", action_name, None, visible, None, *loc, sink);
                }
                DelegateItem::Event { event_name, loc } => {
                    let visible = members.events_of(d.from_layer);
                    canonicalize_reference(names, "event", event_name, None, visible, None, *loc, sink);
                }
                DelegateItem::State { .. } => {}
            }
        }
    }
}

/// Positions (in declaration order) of the declarations with each name.
#[derive(Default)]
struct PositionsByName(HashMap<String, Vec<usize>>);

impl PositionsByName {
    fn new<'d>(names: impl Iterator<Item = &'d str>) -> Self {
        let mut by_name = PositionsByName::default();
        for (position, name) in names.enumerate() {
            by_name.0.entry(name.to_string()).or_default().push(position);
        }
        by_name
    }

    fn positions(&self, name: &str) -> &[usize] {
        self.0.get(name).map_or(&[], Vec::as_slice)
    }
}

/// Where the actions, `refine action`s and events of each (canonical) name are, in `spec`'s
/// lists. Resolution looks a declaration up for every refinement and delegated item; scanning
/// the lists each time made it quadratic (seconds on specs with tens of thousands of them).
struct DeclarationIndex {
    actions: PositionsByName,
    refine_actions: PositionsByName,
    events: PositionsByName,
}

impl DeclarationIndex {
    fn new(spec: &Spec) -> Self {
        DeclarationIndex {
            actions: PositionsByName::new(spec.actions.iter().map(|a| a.name.as_str())),
            refine_actions: PositionsByName::new(spec.refine_actions.iter().map(|ra| ra.name.as_str())),
            events: PositionsByName::new(spec.events.iter().map(|e| e.name.as_str())),
        }
    }
}

/// For each layer, the positions of the items (given by their layer indices) it declares, so
/// a walk of the chain visits each layer's refinements without rescanning all of them.
fn positions_by_layer(layer_count: usize, item_layers: impl Iterator<Item = usize>) -> Vec<Vec<usize>> {
    let mut by_layer = vec![Vec::new(); layer_count];
    for (position, lidx) in item_layers.enumerate() {
        by_layer[lidx].push(position);
    }
    by_layer
}

/// Resolves the flow references written in one layer, by a declaration of `system` (if any).
struct FlowReferenceResolver<'a> {
    names: &'a SourceNames,
    actions: VisibleMembers<'a>,
    events: VisibleMembers<'a>,
    /// The verified view's actions and events (see `canonicalize_reference`).
    view_actions: VisibleMembers<'a>,
    view_events: VisibleMembers<'a>,
    system: Option<&'a str>,
}

impl FlowReferenceResolver<'_> {
    fn action(&self, callee: &mut String, loc: SrcLoc, errors: &mut Vec<String>) {
        canonicalize_reference(self.names, "action", callee, self.system, self.actions, Some(self.view_actions), loc, errors);
    }

    fn event(&self, event: &mut String, loc: SrcLoc, errors: &mut Vec<String>) {
        canonicalize_reference(self.names, "event", event, self.system, self.events, Some(self.view_events), loc, errors);
    }

    /// A header `calls` list. Deduplicated only after canonicalization: `calls Core.Send, Send`
    /// names one action, and listing it twice would count its time twice.
    fn header_calls(&self, calls: &mut Vec<String>, loc: SrcLoc, errors: &mut Vec<String>) {
        for callee in calls.iter_mut() {
            self.action(callee, loc, errors);
        }
        dedupe_keeping_first(calls);
    }

    /// A header `spawns` list; deduplicated after canonicalization like `header_calls`.
    fn header_spawns(&self, spawns: &mut Vec<String>, loc: SrcLoc, errors: &mut Vec<String>) {
        for event in spawns.iter_mut() {
            self.event(event, loc, errors);
        }
        dedupe_keeping_first(spawns);
    }

    /// The `call`/`spawn` statements of one flow body.
    fn flow_body(&self, body: &mut [Stmt], errors: &mut Vec<String>) {
        for_each_stmt_mut(body, &mut |stmt| match &mut stmt.kind {
            StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => self.action(callee, stmt.loc, errors),
            StmtKind::Spawn { event_name, .. } => self.event(event_name, stmt.loc, errors),
            _ => {}
        });
    }

    fn branches(&self, branches: &mut [Branch], errors: &mut Vec<String>) {
        for br in branches {
            self.header_spawns(&mut br.spawns, br.loc, errors);
            self.flow_body(&mut br.body, errors);
        }
    }
}

/// Removes repeated names, keeping the first occurrence of each in place.
fn dedupe_keeping_first(list: &mut Vec<String>) {
    let mut seen = HashSet::new();
    list.retain(|name| seen.insert(name.clone()));
}

/// Canonicalizes the flow references of the declarations in `chain` (the verified view):
/// permission targets, header `calls`/`spawns` lists and `call`/`spawn` statements, including
/// those a `refine action` adds. Done before the view is composed, so each reference is
/// resolved against the layer that wrote it (see `LayerMembers`). A reference written inside a
/// declaration of system `S` prefers `S`'s own member.
fn canonicalize_flow_references(
    names: &SourceNames,
    spec: &mut Spec,
    members: &LayerMembers,
    chain: &[usize],
    errors: &mut Vec<String>,
) {
    let Some(&view_idx) = chain.last() else { return };
    for p in spec.permissions.iter_mut().filter(|p| chain.contains(&p.layer_idx)) {
        members.resolver(names, p.layer_idx, view_idx, None).action(&mut p.action_name, p.loc, errors);
    }
    for act in spec.actions.iter_mut().filter(|a| chain.contains(&a.layer_idx)) {
        let system = system_of(&act.name).map(str::to_string);
        let r = members.resolver(names, act.layer_idx, view_idx, system.as_deref());
        r.header_calls(&mut act.calls, act.loc, errors);
        r.branches(&mut act.branches, errors);
    }
    for ra in spec.refine_actions.iter_mut().filter(|ra| chain.contains(&ra.layer_idx)) {
        // Written in a refinement of the action, so it prefers the refined action's system.
        let system = system_of(&ra.name).map(str::to_string);
        let r = members.resolver(names, ra.layer_idx, view_idx, system.as_deref());
        r.header_calls(&mut ra.calls, ra.loc, errors);
        r.branches(&mut ra.branches, errors);
    }
    for ev in spec.events.iter_mut().filter(|e| chain.contains(&e.layer_idx)) {
        let system = system_of(&ev.name).map(str::to_string);
        let r = members.resolver(names, ev.layer_idx, view_idx, system.as_deref());
        r.header_calls(&mut ev.calls, ev.loc, errors);
        for h in &mut ev.handlers {
            r.header_calls(&mut h.calls, h.loc, errors);
            r.header_spawns(&mut h.spawns, h.loc, errors);
            r.flow_body(&mut h.body, errors);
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
            StmtKind::Call { handlers, .. } | StmtKind::LetCall { handlers, .. } => {
                for h in handlers {
                    for_each_stmt_mut(&mut h.body, f);
                }
            }
            _ => {}
        }
    }
}

/// A delegated fault must be one the delegating layer can raise: declared with `faults { ... }`
/// on the action (or a `refine action`) by that layer or an ancestor. Otherwise an ancestor's
/// handler for a fault nobody raises would be accepted, and a typo would go unnoticed.
fn check_delegated_faults_declared(
    names: &SourceNames,
    spec: &Spec,
    layer_tree: &LayerTree,
    declarations: &DeclarationIndex,
    d: &DelegateDecl,
    errors: &mut Vec<String>,
) {
    let in_delegating_chain = |lidx: usize| layer_tree.sees(d.from_layer, lidx);
    for item in &d.items {
        let DelegateItem::ActionCategories { action_name, categories, loc } = item else {
            continue;
        };
        let actions = declarations.actions.positions(action_name).iter().map(|&i| &spec.actions[i]);
        let refinements = declarations.refine_actions.positions(action_name).iter().map(|&i| &spec.refine_actions[i]);
        for fault in categories.iter().filter_map(|c| c.fault_name()) {
            let declared_by_action = actions
                .clone()
                .any(|a| in_delegating_chain(a.layer_idx) && a.declared_faults.iter().any(|f| f == fault));
            let declared_by_refinement = refinements
                .clone()
                .any(|ra| in_delegating_chain(ra.layer_idx) && ra.declared_faults.iter().any(|f| f == fault));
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

/// For each action name: the fault names that any layer (in this chain or not) delegates for
/// it to a layer of `chain`, and where those delegations are. Collected in one pass over the
/// delegations, in declaration order, rather than once per action.
fn faults_delegated_into_chain(delegates: &[DelegateDecl], chain: &[usize]) -> HashMap<String, (Vec<String>, Vec<SrcLoc>)> {
    let mut by_action: HashMap<String, (Vec<String>, Vec<SrcLoc>)> = HashMap::new();
    for d in delegates {
        if !d.target_layer_idx.is_some_and(|t| chain.contains(&t)) {
            continue;
        }
        for item in &d.items {
            let DelegateItem::ActionCategories { action_name, categories, loc } = item else {
                continue;
            };
            let (faults, delegated_at) = by_action.entry(action_name.clone()).or_default();
            delegated_at.push(*loc);
            for fname in categories.iter().filter_map(|c| c.fault_name()) {
                if !faults.iter().any(|f| f == fname) {
                    faults.push(fname.to_string());
                }
            }
        }
    }
    by_action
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
    if parent_state_idx.is_none() && spec.member_layers.state_only_below(&rr.name, &entry.parent_state, lidx) {
        errors.push(format!(
            "{}: refine error: map target: {}",
            names.at(entry.loc),
            lower_layer_member_error("state", &entry.parent_state)
        ));
    } else if parent_state_idx.is_none() {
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
                let merged_system = &mut spec.systems[merged];
                merged_system.redeclared_at.push(sys.loc);
                merged_system.redeclared_at.extend(sys.redeclared_at);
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
    for f in &mut spec.functions {
        f.system_idx = f.system_idx.and_then(|s| new_index[s]);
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

/// Whether action `action_name`, as declared or refined by `layer_idx` or an ancestor, has a
/// branch for `cat`.
fn layer_or_ancestor_handles_action_cat(
    spec: &Spec,
    layer_tree: &LayerTree,
    declarations: &DeclarationIndex,
    layer_idx: usize,
    action_name: &str,
    cat: &ErrorCategory,
) -> bool {
    let visible = |decl_layer: usize| layer_tree.sees(layer_idx, decl_layer);
    let handled_by_action = declarations.actions.positions(action_name).iter().any(|&i| {
        let a = &spec.actions[i];
        visible(a.layer_idx) && a.branches.iter().any(|b| &b.category == cat)
    });
    handled_by_action
        || declarations.refine_actions.positions(action_name).iter().any(|&i| {
            let ra = &spec.refine_actions[i];
            visible(ra.layer_idx) && ra.branches.iter().any(|b| &b.category == cat)
        })
}

fn layer_or_ancestor_handles_event(
    spec: &Spec,
    layer_tree: &LayerTree,
    declarations: &DeclarationIndex,
    layer_idx: usize,
    event_name: &str,
) -> bool {
    declarations
        .events
        .positions(event_name)
        .iter()
        .any(|&i| layer_tree.sees(layer_idx, spec.events[i].layer_idx))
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

/// Where action and event references point, resolved exactly as `resolve_layers` resolves
/// them (each in the layer that wrote it, see `LayerMembers`) but without composing a view:
/// for tools that show or check every layer's references at once (the web studio's graphs
/// and its refusal to delete a declaration that is still referenced).
pub struct MemberReferences {
    tree: LayerTree,
    actions: DeclaredMembers,
    events: DeclaredMembers,
}

impl MemberReferences {
    /// `layers` with their `parent_idx` links set; `actions` and `events` are the declarations
    /// as (layer index, canonical name), e.g. `Pay.F` for `action F` after `system Pay`.
    pub fn new<'d>(
        layers: &[LayerDecl],
        actions: impl Iterator<Item = (usize, &'d str)>,
        events: impl Iterator<Item = (usize, &'d str)>,
    ) -> Self {
        MemberReferences { tree: LayerTree::new(layers), actions: DeclaredMembers::new(actions), events: DeclaredMembers::new(events) }
    }

    /// The canonical name of the action that `name`, written in layer `written_in` (inside a
    /// declaration of `referrer_system`, if any), refers to; `None` if it is unknown or
    /// ambiguous there.
    pub fn action(&self, written_in: usize, referrer_system: Option<&str>, name: &str) -> Option<String> {
        let visible = VisibleMembers { members: &self.actions, tree: &self.tree, layer: written_in };
        Self::canonical(name, resolve_member_reference(name, referrer_system, visible))
    }

    /// Like `action`, for an event reference.
    pub fn event(&self, written_in: usize, referrer_system: Option<&str>, name: &str) -> Option<String> {
        let visible = VisibleMembers { members: &self.events, tree: &self.tree, layer: written_in };
        Self::canonical(name, resolve_member_reference(name, referrer_system, visible))
    }

    /// Whether layer `viewer` sees the declarations of layer `declared_in` (its own or an
    /// ancestor's).
    pub fn sees(&self, viewer: usize, declared_in: usize) -> bool {
        self.tree.sees(viewer, declared_in)
    }

    fn canonical(name: &str, resolved: MemberRef) -> Option<String> {
        match resolved {
            MemberRef::AlreadyCanonical => Some(name.to_string()),
            MemberRef::Resolved(canonical) => Some(canonical),
            MemberRef::Unknown | MemberRef::Ambiguous(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `layers` stacked layers over a base of `actions` actions; every other layer refines each
    /// action with its own fault and delegates the base fault back to the base layer. The
    /// shape of `tests/specs/layers/many_refinements_and_delegations_stress.bspec`.
    fn stress_spec_source(layers: usize, actions: usize) -> String {
        let mut src = String::from("layer l0\nresource R { states { A } initial A v: int }\n");
        for a in 0..actions {
            src.push_str(&format!(
                "action F{a}(r: R) faults {{ X0 }} {{ on NotFound on ResourceUnavailable on Timeout on Ok on X0 }}\n"
            ));
        }
        for l in 1..layers {
            src.push_str(&format!("layer l{l} refines l{}\n", l - 1));
            for a in 0..actions {
                src.push_str(&format!("refine action F{a} faults {{ X{l} }} {{ on X{l} }}\n"));
            }
            src.push_str("delegate to l0 {\n");
            for a in 0..actions {
                src.push_str(&format!("    action F{a} {{ X0 }}\n"));
            }
            src.push_str("}\n");
        }
        src
    }

    fn parse(src: &str) -> Spec {
        let mut spec = Spec::default();
        crate::parser::parse_into_spec("stress.bspec", src, &mut spec).expect("parses");
        spec
    }

    /// 25,200 refinements and as many delegated items: resolution looked each one up by
    /// scanning every declaration and walking the layer chain (8.9 s for the leaf view in a
    /// debug build; 0.5 s now, parsing included).
    #[test]
    fn many_refinements_resolve_quickly() {
        let (layers, actions) = (64, 400);
        let parsed = parse(&stress_spec_source(layers, actions));
        let started = std::time::Instant::now();
        let mut leaf = parsed.clone();
        resolve_layers("stress.bspec", &mut leaf, Some("l63")).expect("resolves");
        assert!(started.elapsed() < std::time::Duration::from_secs(5), "took {:?}", started.elapsed());

        let f0 = leaf.actions.iter().find(|a| a.name == "F0").expect("F0 in the leaf view");
        assert_eq!(f0.declared_faults.len(), layers, "X0 plus one fault per refining layer");
        assert_eq!(f0.refined_at.len(), 2 * (layers - 1), "every refinement and delegation of F0");
        // Refined branches go before `on Ok`, in chain order.
        let categories: Vec<&str> = f0.branches.iter().map(|b| b.category.as_str()).collect();
        assert_eq!(categories[3..6], ["X1", "X2", "X3"]);
        assert_eq!(categories[3 + layers - 1], "Ok");

        // A middle layer's view sees only its own chain's refinements.
        let mut middle = parsed;
        resolve_layers("stress.bspec", &mut middle, Some("l10")).expect("resolves");
        let f0 = middle.actions.iter().find(|a| a.name == "F0").expect("F0 in the l10 view");
        assert_eq!(f0.declared_faults.len(), 11);
    }

    #[test]
    fn layer_tree_sees_own_layer_and_ancestors_only() {
        let spec = parse("layer base\nlayer a refines base\nlayer a2 refines a\nlayer b refines base\nlayer other\n");
        let mut spec = spec;
        let names = SourceNames::new("t.bspec", &spec);
        link_layer_parents(&names, &mut spec, &mut Vec::new());
        let tree = LayerTree::new(&spec.layers);
        let idx = |name: &str| spec.layers.iter().position(|l| l.name == name).unwrap();
        let (base, a, a2, b, other) = (idx("base"), idx("a"), idx("a2"), idx("b"), idx("other"));
        for (viewer, declared_in) in [(base, base), (a, base), (a2, base), (a2, a), (b, base), (other, other)] {
            assert!(tree.sees(viewer, declared_in), "{} sees {}", viewer, declared_in);
        }
        for (viewer, declared_in) in [(base, a), (a, a2), (a, b), (b, a), (a2, b), (other, base), (base, other)] {
            assert!(!tree.sees(viewer, declared_in), "{} does not see {}", viewer, declared_in);
        }
    }
}

/// The kinds of declaration a reference can name besides actions and events (those are
/// resolved by `canonicalize_flow_references`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum DeclKind {
    ResourceType,
    Group,
    Relation,
    System,
}

impl DeclKind {
    /// How the kind is named in messages (like sema's "unknown ..." errors).
    fn noun(self) -> &'static str {
        match self {
            DeclKind::ResourceType => "resource type",
            DeclKind::Group => "group",
            DeclKind::Relation => "relation",
            DeclKind::System => "system",
        }
    }
}

/// A name written in layer `layer` that refers to a resource, group, relation or system.
struct NameReference<'s> {
    kind: DeclKind,
    name: &'s str,
    loc: SrcLoc,
    layer: usize,
}

/// Collects the resource, group, relation and system names that the declarations of one
/// layer refer to.
struct ReferenceCollector<'s, 'c> {
    /// The layers of the view: references written elsewhere are not collected.
    chain: &'c [usize],
    /// The layer of the declaration being collected.
    layer: usize,
    /// Parameter and local variable names currently in scope inside a flow body.
    bound_vars: Vec<&'s str>,
    found: Vec<NameReference<'s>>,
}

impl<'s> ReferenceCollector<'s, '_> {
    /// The collector for a declaration written in `layer`, if that layer is in the view.
    fn written_in(&mut self, layer: usize) -> Option<&mut Self> {
        self.layer = layer;
        self.chain.contains(&layer).then_some(self)
    }

    fn add(&mut self, kind: DeclKind, name: &'s str, loc: SrcLoc) {
        self.found.push(NameReference { kind, name, loc, layer: self.layer });
    }

    fn value_type(&mut self, ty: &'s ValueType, loc: SrcLoc) {
        if let ValueType::Resource { name, .. } = ty {
            self.add(DeclKind::ResourceType, name, loc);
        }
    }

    fn params(&mut self, params: &'s [ParamDecl]) {
        for p in params {
            self.value_type(&p.ty, p.loc);
        }
    }

    fn fields(&mut self, fields: &'s [FieldDecl]) {
        for f in fields {
            self.value_type(&f.ty, f.loc);
        }
    }

    /// The owner of a qualified flow name (`Pay` in `action Pay.F`).
    fn qualified_owner(&mut self, flow_name: &'s str, loc: SrcLoc) {
        if let Some(system) = system_of(flow_name) {
            self.add(DeclKind::System, system, loc);
        }
    }

    fn expr(&mut self, expr: &'s Expr) {
        match &expr.kind {
            ExprKind::RelCall { name, arg0, arg1, .. } => {
                self.add(DeclKind::Relation, name, expr.loc);
                self.expr(arg0);
                self.expr(arg1);
            }
            ExprKind::InGroup { actor, group_name, .. } => {
                self.add(DeclKind::Group, group_name, expr.loc);
                self.expr(actor);
            }
            ExprKind::Quant { res_name, body, .. } => {
                self.add(DeclKind::ResourceType, res_name, expr.loc);
                self.expr(body);
            }
            ExprKind::Field { target, .. } => self.expr(target),
            ExprKind::Unary { operand, .. } => self.expr(operand),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => {}
        }
    }

    fn stmts(&mut self, body: &'s [Stmt]) {
        for stmt in body {
            match &stmt.kind {
                StmtKind::LetCall { var_name, args, .. } => {
                    args.iter().for_each(|a| self.expr(a));
                    self.bound_vars.push(var_name);
                }
                StmtKind::Call { args, .. } | StmtKind::Spawn { args, .. } => {
                    args.iter().for_each(|a| self.expr(a));
                }
                StmtKind::Assign { value, .. } | StmtKind::Return { value } => self.expr(value),
                StmtKind::Create { var_name, res_name, fields } | StmtKind::Upsert { var_name, res_name, fields } => {
                    self.add(DeclKind::ResourceType, res_name, stmt.loc);
                    fields.iter().for_each(|(_, v)| self.expr(v));
                    if let Some(v) = var_name {
                        self.bound_vars.push(v);
                    }
                }
                StmtKind::Delete { target_name, by_key } => {
                    // `delete R by(key)` names a resource; `delete x` a row variable.
                    if let Some(key) = by_key {
                        self.add(DeclKind::ResourceType, target_name, stmt.loc);
                        self.expr(key);
                    }
                }
                StmtKind::Query { var_name, res_name, filter_values, .. } => {
                    self.add(DeclKind::ResourceType, res_name, stmt.loc);
                    filter_values.iter().flatten().for_each(|v| self.expr(v));
                    if let Some(v) = var_name {
                        self.bound_vars.push(v);
                    }
                }
                StmtKind::ForQuery { var_name, res_name, filter_values, body, .. } => {
                    self.add(DeclKind::ResourceType, res_name, stmt.loc);
                    filter_values.iter().flatten().for_each(|v| self.expr(v));
                    let saved = self.bound_vars.len();
                    self.bound_vars.push(var_name);
                    self.stmts(body);
                    self.bound_vars.truncate(saved);
                }
                StmtKind::Assume { cond } => self.expr(cond),
                StmtKind::FnCall { args, .. } => args.iter().for_each(|a| self.expr(a)),
                StmtKind::ReturnQuery { res_name, filter_values, .. } => {
                    self.add(DeclKind::ResourceType, res_name, stmt.loc);
                    filter_values.iter().flatten().for_each(|v| self.expr(v));
                }
                StmtKind::If { cond, then_body, else_body } => {
                    self.expr(cond);
                    let saved = self.bound_vars.len();
                    self.stmts(then_body);
                    self.bound_vars.truncate(saved);
                    self.stmts(else_body);
                    self.bound_vars.truncate(saved);
                }
                // A lock is a row variable in scope or, when unbound, a resource table lock.
                StmtKind::Tx { locks, body, .. } => {
                    for l in locks {
                        if !self.bound_vars.contains(&l.as_str()) {
                            self.add(DeclKind::ResourceType, l, stmt.loc);
                        }
                    }
                    self.stmts(body);
                }
            }
        }
    }
}

/// Every resource, group, relation and system name the declarations of the layers in `chain`
/// refer to, each with the layer that wrote it.
fn name_references_in_chain<'s>(spec: &'s Spec, tree: &LayerTree, chain: &[usize]) -> Vec<NameReference<'s>> {
    let mut collector = ReferenceCollector { chain, layer: 0, bound_vars: Vec::new(), found: Vec::new() };
    for r in &spec.resources {
        if let Some(c) = collector.written_in(r.layer_idx) {
            c.fields(&r.fields);
        }
    }
    for rr in &spec.refine_resources {
        if let Some(c) = collector.written_in(rr.layer_idx) {
            c.fields(&rr.added_fields);
        }
    }
    for rel in &spec.relations {
        if let Some(c) = collector.written_in(rel.layer_idx) {
            c.value_type(&rel.left_type, rel.loc);
            c.value_type(&rel.right_type, rel.loc);
        }
    }
    for g in &spec.groups {
        if let Some(c) = collector.written_in(g.layer_idx) {
            g.parents.iter().for_each(|p| c.add(DeclKind::Group, p, g.loc));
        }
    }
    for s in &spec.systems {
        if let Some(c) = collector.written_in(s.layer_idx) {
            s.groups.iter().for_each(|g| c.add(DeclKind::Group, g, s.loc));
        }
    }
    for rule in &spec.rules {
        if let Some(c) = collector.written_in(rule.layer_idx) {
            c.expr(&rule.body);
        }
    }
    for p in &spec.permissions {
        if let Some(c) = collector.written_in(p.layer_idx) {
            c.expr(&p.body);
        }
    }
    for lv in &spec.liveness {
        if let Some(c) = collector.written_in(lv.layer_idx) {
            c.add(DeclKind::ResourceType, &lv.res_name, lv.loc);
        }
    }
    for act in &spec.actions {
        if let Some(c) = collector.written_in(act.layer_idx) {
            c.qualified_owner(&act.name, act.loc);
            c.params(&act.params);
            if let Some(ty) = &act.return_type {
                c.value_type(ty, act.loc);
            }
            c.bound_vars.clear();
            c.bound_vars.push("actor");
            c.bound_vars.extend(act.params.iter().map(|p| p.name.as_str()));
            let base_len = c.bound_vars.len();
            for b in &act.branches {
                c.bound_vars.truncate(base_len);
                c.stmts(&b.body);
            }
            c.bound_vars.clear();
        }
    }
    for ra in &spec.refine_actions {
        let target_act = spec
            .actions
            .iter()
            .find(|a| a.name == ra.name && tree.sees(ra.layer_idx, a.layer_idx));
        if let Some(c) = collector.written_in(ra.layer_idx) {
            c.bound_vars.clear();
            c.bound_vars.push("actor");
            if let Some(act) = target_act {
                c.bound_vars.extend(act.params.iter().map(|p| p.name.as_str()));
            }
            let base_len = c.bound_vars.len();
            for b in &ra.branches {
                c.bound_vars.truncate(base_len);
                c.stmts(&b.body);
            }
            c.bound_vars.clear();
        }
    }
    for ev in &spec.events {
        if let Some(c) = collector.written_in(ev.layer_idx) {
            c.qualified_owner(&ev.name, ev.loc);
            c.params(&ev.params);
            c.bound_vars.clear();
            c.bound_vars.extend(ev.params.iter().map(|p| p.name.as_str()));
            let base_len = c.bound_vars.len();
            for h in &ev.handlers {
                c.bound_vars.truncate(base_len);
                c.stmts(&h.body);
            }
            c.bound_vars.clear();
        }
    }
    collector.found
}

/// Which layers declare each field, state and system name, over the whole spec (see
/// `MemberLayers`). Sema checks field, state and bare system references against it: like a
/// resource name, a member only a lower layer declares is an error.
fn member_layers(spec: &Spec, tree: &LayerTree) -> MemberLayers {
    let mut members = MemberLayers {
        layer_span: tree.entered.iter().copied().zip(tree.exited.iter().copied()).collect(),
        ..MemberLayers::default()
    };
    let mut add = |res: &str, fields: &[FieldDecl], states: &[String], layer: usize| {
        for f in fields {
            members.fields.entry((res.to_string(), f.name.clone())).or_default().push(layer);
        }
        for st in states {
            members.states.entry((res.to_string(), st.clone())).or_default().push(layer);
        }
    };
    for r in &spec.resources {
        add(&r.name, &r.fields, &r.states, r.layer_idx);
    }
    for rr in &spec.refine_resources {
        add(&rr.name, &rr.added_fields, &rr.added_states, rr.layer_idx);
    }
    for s in &spec.systems {
        members.systems.entry(s.name.clone()).or_default().push(s.layer_idx);
    }
    members
}

/// An index column (of a resource declaration or a `refine resource`) must be a field the
/// index's layer sees: in a lower view the index would otherwise pick up a lower layer's field.
fn check_index_columns_visible_to_writer(names: &SourceNames, spec: &Spec, chain: &[usize], errors: &mut Vec<String>) {
    let indexes = (spec.resources.iter().map(|r| (&r.name, &r.indexes, r.layer_idx)))
        .chain(spec.refine_resources.iter().map(|rr| (&rr.name, &rr.added_indexes, rr.layer_idx)));
    for (res, indexes, layer) in indexes {
        if !chain.contains(&layer) {
            continue;
        }
        for ix in indexes {
            for col in &ix.columns {
                if spec.member_layers.field_only_below(res, col, layer) {
                    let error = format!("{}: semantic error: {}", names.at(ix.loc), lower_layer_member_error("field", col));
                    if !errors.contains(&error) {
                        errors.push(error);
                    }
                }
            }
        }
    }
}

/// A reference to a resource, group, relation or system means what it means in the layer that
/// wrote it, like a flow reference (see `LayerMembers`): it must name a declaration of that
/// layer or an ancestor. One that only a lower layer declares would mean something different in
/// each leaf (or nothing in the writer's own view), so it is an error, reported the same in
/// every view that contains the writer. A name nobody declares is left to sema's "unknown".
fn check_references_visible_to_writer(names: &SourceNames, spec: &Spec, tree: &LayerTree, chain: &[usize], errors: &mut Vec<String>) {
    let mut declared_in: HashMap<(DeclKind, &str), Vec<usize>> = HashMap::new();
    let declarations = (spec.resources.iter().map(|r| (DeclKind::ResourceType, r.name.as_str(), r.layer_idx)))
        .chain(spec.groups.iter().map(|g| (DeclKind::Group, g.name.as_str(), g.layer_idx)))
        .chain(spec.relations.iter().map(|r| (DeclKind::Relation, r.name.as_str(), r.layer_idx)))
        .chain(spec.systems.iter().map(|s| (DeclKind::System, s.name.as_str(), s.layer_idx)));
    for (kind, name, layer) in declarations {
        declared_in.entry((kind, name)).or_default().push(layer);
    }
    for reference in name_references_in_chain(spec, tree, chain) {
        // A name no layer declares (or a lock naming a row variable) is left to sema.
        let Some(layers) = declared_in.get(&(reference.kind, reference.name)) else { continue };
        let visible = layers.iter().any(|&d| tree.sees(reference.layer, d));
        let declared_below = layers.iter().any(|&d| tree.sees(d, reference.layer));
        if !visible && declared_below {
            let error = format!(
                "{}: semantic error: unknown {} '{}': only a lower layer declares it, and a layer can only refer to its own and its ancestors' declarations",
                names.at(reference.loc),
                reference.kind.noun(),
                reference.name
            );
            if !errors.contains(&error) {
                errors.push(error);
            }
        }
    }
}

/// Hygienically expands all `StmtKind::FnCall` statements across actions and events into their
/// target `FnDecl` bodies, substituting parameters and alpha-renaming local bindings.
pub fn expand_fn_calls(spec: &mut Spec) {
    if spec.functions.is_empty() {
        return;
    }
    let fns = spec.functions.clone();
    let mut counter: usize = 0;
    for act in &mut spec.actions {
        for br in &mut act.branches {
            br.body = expand_stmt_list(&br.body, &fns, &mut counter, 0);
        }
    }
    for ev in &mut spec.events {
        for h in &mut ev.handlers {
            h.body = expand_stmt_list(&h.body, &fns, &mut counter, 0);
        }
    }
}

fn find_fn<'a>(fns: &'a [FnDecl], name: &str) -> Option<&'a FnDecl> {
    fns.iter().find(|f| f.name == name)
}

fn expand_stmt_list(stmts: &[Stmt], fns: &[FnDecl], counter: &mut usize, depth: usize) -> Vec<Stmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for st in stmts {
        match &st.kind {
            StmtKind::FnCall { name, args } if depth < 32 => {
                if let Some(f) = find_fn(fns, name) {
                    *counter += 1;
                    let cid = *counter;
                    let mut expr_map: HashMap<String, Expr> = HashMap::new();
                    let mut ident_map: HashMap<String, String> = HashMap::new();
                    for (p, arg) in f.params.iter().zip(args.iter()) {
                        expr_map.insert(p.name.clone(), arg.clone());
                        if let ExprKind::Ident { name: an, state_res_idx: None, system_idx: None, .. } = &arg.kind {
                            ident_map.insert(p.name.clone(), an.clone());
                        }
                    }
                    let mut local_map: HashMap<String, String> = HashMap::new();
                    let subst = subst_stmts(&f.body, &expr_map, &ident_map, &mut local_map, cid);
                    out.extend(expand_stmt_list(&subst, fns, counter, depth + 1));
                    continue;
                }
                out.push(st.clone());
            }
            StmtKind::Tx { label, locks, body } => {
                out.push(Stmt {
                    loc: st.loc,
                    kind: StmtKind::Tx {
                        label: label.clone(),
                        locks: locks.clone(),
                        body: expand_stmt_list(body, fns, counter, depth),
                    },
                });
            }
            StmtKind::If { cond, then_body, else_body } => {
                out.push(Stmt {
                    loc: st.loc,
                    kind: StmtKind::If {
                        cond: cond.clone(),
                        then_body: expand_stmt_list(then_body, fns, counter, depth),
                        else_body: expand_stmt_list(else_body, fns, counter, depth),
                    },
                });
            }
            StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } => {
                out.push(Stmt {
                    loc: st.loc,
                    kind: StmtKind::ForQuery {
                        var_name: var_name.clone(),
                        res_name: res_name.clone(),
                        filter_cols: filter_cols.clone(),
                        filter_values: filter_values.clone(),
                        body: expand_stmt_list(body, fns, counter, depth),
                    },
                });
            }
            StmtKind::Call { callee, args, retries, best_effort, has_arg_list, handlers } => {
                let new_handlers = handlers
                    .iter()
                    .map(|h| CallHandler {
                        loc: h.loc,
                        category: h.category.clone(),
                        body: expand_stmt_list(&h.body, fns, counter, depth),
                    })
                    .collect();
                out.push(Stmt {
                    loc: st.loc,
                    kind: StmtKind::Call {
                        callee: callee.clone(),
                        args: args.clone(),
                        retries: *retries,
                        best_effort: *best_effort,
                        has_arg_list: *has_arg_list,
                        handlers: new_handlers,
                    },
                });
            }
            StmtKind::LetCall { var_name, callee, args, retries, best_effort, has_arg_list, handlers } => {
                let new_handlers = handlers
                    .iter()
                    .map(|h| CallHandler {
                        loc: h.loc,
                        category: h.category.clone(),
                        body: expand_stmt_list(&h.body, fns, counter, depth),
                    })
                    .collect();
                out.push(Stmt {
                    loc: st.loc,
                    kind: StmtKind::LetCall {
                        var_name: var_name.clone(),
                        callee: callee.clone(),
                        args: args.clone(),
                        retries: *retries,
                        best_effort: *best_effort,
                        has_arg_list: *has_arg_list,
                        handlers: new_handlers,
                    },
                });
            }
            _ => out.push(st.clone()),
        }
    }
    out
}

fn subst_ident(name: &str, ident_map: &HashMap<String, String>, local_map: &HashMap<String, String>) -> String {
    if let Some(n) = local_map.get(name) {
        n.clone()
    } else if let Some(n) = ident_map.get(name) {
        n.clone()
    } else {
        name.to_string()
    }
}

fn subst_expr(
    e: &Expr,
    expr_map: &HashMap<String, Expr>,
    local_map: &HashMap<String, String>,
) -> Expr {
    let kind = match &e.kind {
        ExprKind::IntLit(v) => ExprKind::IntLit(*v),
        ExprKind::BoolLit(b) => ExprKind::BoolLit(*b),
        ExprKind::Ident { name, state_res_idx, state_val_idx: _, system_idx } => {
            if state_res_idx.is_none() && system_idx.is_none() {
                if let Some(local) = local_map.get(name) {
                    ExprKind::Ident {
                        name: local.clone(),
                        state_res_idx: None,
                        state_val_idx: None,
                        system_idx: None,
                    }
                } else if let Some(rep) = expr_map.get(name) {
                    return rep.clone();
                } else {
                    e.kind.clone()
                }
            } else {
                e.kind.clone()
            }
        }
        ExprKind::Field { target, field, res_idx, field_idx } => ExprKind::Field {
            target: Box::new(subst_expr(target, expr_map, local_map)),
            field: field.clone(),
            res_idx: *res_idx,
            field_idx: *field_idx,
        },
        ExprKind::RelCall { name, arg0, arg1, rel_idx } => ExprKind::RelCall {
            name: name.clone(),
            arg0: Box::new(subst_expr(arg0, expr_map, local_map)),
            arg1: Box::new(subst_expr(arg1, expr_map, local_map)),
            rel_idx: *rel_idx,
        },
        ExprKind::InGroup { actor, group_name, group_idx } => ExprKind::InGroup {
            actor: Box::new(subst_expr(actor, expr_map, local_map)),
            group_name: group_name.clone(),
            group_idx: *group_idx,
        },
        ExprKind::Unary { op, operand } => ExprKind::Unary {
            op: *op,
            operand: Box::new(subst_expr(operand, expr_map, local_map)),
        },
        ExprKind::Binary { op, lhs, rhs } => ExprKind::Binary {
            op: *op,
            lhs: Box::new(subst_expr(lhs, expr_map, local_map)),
            rhs: Box::new(subst_expr(rhs, expr_map, local_map)),
        },
        ExprKind::Quant { is_forall, var_name, res_name, res_idx, body } => {
            let mut inner_local = local_map.clone();
            inner_local.remove(var_name);
            let mut inner_expr = expr_map.clone();
            inner_expr.remove(var_name);
            ExprKind::Quant {
                is_forall: *is_forall,
                var_name: var_name.clone(),
                res_name: res_name.clone(),
                res_idx: *res_idx,
                body: Box::new(subst_expr(body, &inner_expr, &inner_local)),
            }
        }
    };
    Expr {
        loc: e.loc,
        kind,
        ty: e.ty.clone(),
        origin_layer: e.origin_layer,
    }
}

fn subst_stmts(
    stmts: &[Stmt],
    expr_map: &HashMap<String, Expr>,
    ident_map: &HashMap<String, String>,
    local_map: &mut HashMap<String, String>,
    cid: usize,
) -> Vec<Stmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for st in stmts {
        let kind = match &st.kind {
            StmtKind::FnCall { name, args } => StmtKind::FnCall {
                name: name.clone(),
                args: args.iter().map(|a| subst_expr(a, expr_map, local_map)).collect(),
            },
            StmtKind::Call { callee, args, retries, best_effort, has_arg_list, handlers } => StmtKind::Call {
                callee: callee.clone(),
                args: args.iter().map(|a| subst_expr(a, expr_map, local_map)).collect(),
                retries: *retries,
                best_effort: *best_effort,
                has_arg_list: *has_arg_list,
                handlers: handlers
                    .iter()
                    .map(|h| {
                        let mut hl = local_map.clone();
                        CallHandler {
                            loc: h.loc,
                            category: h.category.clone(),
                            body: subst_stmts(&h.body, expr_map, ident_map, &mut hl, cid),
                        }
                    })
                    .collect(),
            },
            StmtKind::LetCall { var_name, callee, args, retries, best_effort, has_arg_list, handlers } => {
                let sargs = args.iter().map(|a| subst_expr(a, expr_map, local_map)).collect();
                let shandlers = handlers
                    .iter()
                    .map(|h| {
                        let mut hl = local_map.clone();
                        CallHandler {
                            loc: h.loc,
                            category: h.category.clone(),
                            body: subst_stmts(&h.body, expr_map, ident_map, &mut hl, cid),
                        }
                    })
                    .collect();
                let fresh = format!("{}__fn{}", var_name, cid);
                local_map.insert(var_name.clone(), fresh.clone());
                StmtKind::LetCall {
                    var_name: fresh,
                    callee: callee.clone(),
                    args: sargs,
                    retries: *retries,
                    best_effort: *best_effort,
                    has_arg_list: *has_arg_list,
                    handlers: shandlers,
                }
            }
            StmtKind::Spawn { event_name, args, has_arg_list } => StmtKind::Spawn {
                event_name: event_name.clone(),
                args: args.iter().map(|a| subst_expr(a, expr_map, local_map)).collect(),
                has_arg_list: *has_arg_list,
            },
            StmtKind::Assign { target_name, field_name, value } => StmtKind::Assign {
                target_name: subst_ident(target_name, ident_map, local_map),
                field_name: field_name.clone(),
                value: subst_expr(value, expr_map, local_map),
            },
            StmtKind::Create { var_name, res_name, fields } => {
                let sfields = fields
                    .iter()
                    .map(|(k, v)| (k.clone(), subst_expr(v, expr_map, local_map)))
                    .collect();
                let fresh = var_name.as_ref().map(|vn| {
                    let f = format!("{}__fn{}", vn, cid);
                    local_map.insert(vn.clone(), f.clone());
                    f
                });
                StmtKind::Create {
                    var_name: fresh,
                    res_name: res_name.clone(),
                    fields: sfields,
                }
            }
            StmtKind::Upsert { var_name, res_name, fields } => {
                let sfields = fields
                    .iter()
                    .map(|(k, v)| (k.clone(), subst_expr(v, expr_map, local_map)))
                    .collect();
                let fresh = var_name.as_ref().map(|vn| {
                    let f = format!("{}__fn{}", vn, cid);
                    local_map.insert(vn.clone(), f.clone());
                    f
                });
                StmtKind::Upsert {
                    var_name: fresh,
                    res_name: res_name.clone(),
                    fields: sfields,
                }
            }
            StmtKind::Delete { target_name, by_key } => StmtKind::Delete {
                target_name: if by_key.is_some() {
                    target_name.clone()
                } else {
                    subst_ident(target_name, ident_map, local_map)
                },
                by_key: by_key.as_ref().map(|e| subst_expr(e, expr_map, local_map)),
            },
            StmtKind::Query { var_name, res_name, filter_cols, filter_values } => {
                let sfv = filter_values
                    .iter()
                    .map(|o| o.as_ref().map(|e| subst_expr(e, expr_map, local_map)))
                    .collect();
                let fresh = var_name.as_ref().map(|vn| {
                    let f = format!("{}__fn{}", vn, cid);
                    local_map.insert(vn.clone(), f.clone());
                    f
                });
                StmtKind::Query {
                    var_name: fresh,
                    res_name: res_name.clone(),
                    filter_cols: filter_cols.clone(),
                    filter_values: sfv,
                }
            }
            StmtKind::Return { value } => StmtKind::Return {
                value: subst_expr(value, expr_map, local_map),
            },
            StmtKind::ReturnQuery { res_name, filter_cols, filter_values } => StmtKind::ReturnQuery {
                res_name: res_name.clone(),
                filter_cols: filter_cols.clone(),
                filter_values: filter_values
                    .iter()
                    .map(|o| o.as_ref().map(|e| subst_expr(e, expr_map, local_map)))
                    .collect(),
            },
            StmtKind::Assume { cond } => StmtKind::Assume {
                cond: subst_expr(cond, expr_map, local_map),
            },
            StmtKind::If { cond, then_body, else_body } => {
                let sc = subst_expr(cond, expr_map, local_map);
                let mut tl = local_map.clone();
                let mut el = local_map.clone();
                StmtKind::If {
                    cond: sc,
                    then_body: subst_stmts(then_body, expr_map, ident_map, &mut tl, cid),
                    else_body: subst_stmts(else_body, expr_map, ident_map, &mut el, cid),
                }
            }
            StmtKind::Tx { label, locks, body } => StmtKind::Tx {
                label: label.clone(),
                locks: locks.iter().map(|l| subst_ident(l, ident_map, local_map)).collect(),
                body: subst_stmts(body, expr_map, ident_map, local_map, cid),
            },
            StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } => {
                let sfv = filter_values
                    .iter()
                    .map(|o| o.as_ref().map(|e| subst_expr(e, expr_map, local_map)))
                    .collect();
                let mut fl = local_map.clone();
                let fresh = format!("{}__fn{}", var_name, cid);
                fl.insert(var_name.clone(), fresh.clone());
                StmtKind::ForQuery {
                    var_name: fresh,
                    res_name: res_name.clone(),
                    filter_cols: filter_cols.clone(),
                    filter_values: sfv,
                    body: subst_stmts(body, expr_map, ident_map, &mut fl, cid),
                }
            }
        };
        out.push(Stmt { loc: st.loc, kind });
    }
    out
}
