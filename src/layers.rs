use crate::ast::*;

/// Composes layers up to `target_layer` (or the deepest leaf layer if `None`),
/// applies `refine resource` / `refine action`, validates `map state` and
/// `delegate to` completeness, and computes per-action `required_env_faults`.
pub fn resolve_layers(
    filename: &str,
    spec: &mut Spec,
    target_layer_name: Option<&str>,
) -> Result<usize, Vec<String>> {
    let mut errors = Vec::new();

    if spec.layers.is_empty() {
        spec.layers.push(LayerDecl {
            name: "default".to_string(),
            parent_name: None,
            parent_idx: None,
            loc: SrcLoc { line: 1, col: 1 },
        });
    }

    // 1. Resolve layer parent links and detect cycles.
    let n_layers = spec.layers.len();
    for i in 0..n_layers {
        if let Some(ref pname) = spec.layers[i].parent_name.clone() {
            match spec.layers.iter().position(|l| &l.name == pname) {
                Some(pidx) => spec.layers[i].parent_idx = Some(pidx),
                None => errors.push(format!(
                    "{}:{}:{}: layer error: unknown parent layer '{}'",
                    filename, spec.layers[i].loc.line, spec.layers[i].loc.col, pname
                )),
            }
        }
    }
    for i in 0..n_layers {
        let mut cur = spec.layers[i].parent_idx;
        let mut steps = 0;
        while let Some(p) = cur {
            if p == i {
                errors.push(format!(
                    "{}:{}:{}: layer error: refinement cycle involving layer '{}'",
                    filename, spec.layers[i].loc.line, spec.layers[i].loc.col, spec.layers[i].name
                ));
                break;
            }
            cur = spec.layers[p].parent_idx;
            steps += 1;
            if steps > n_layers {
                break;
            }
        }
    }

    // 2. Resolve target layer index (default: deepest leaf layer).
    let target_idx = if let Some(name) = target_layer_name {
        match spec.layers.iter().position(|l| l.name == name) {
            Some(idx) => idx,
            None => {
                errors.push(format!("{}: layer error: unknown layer '{}'", filename, name));
                return Err(errors);
            }
        }
    } else {
        // Pick the deepest layer in the refinement chain.
        let mut best_idx = 0;
        let mut best_depth = 0;
        for i in 0..n_layers {
            let d = layer_depth(&spec.layers, i);
            if d >= best_depth {
                best_depth = d;
                best_idx = i;
            }
        }
        best_idx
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

    // 3. Resolve delegate targets.
    for d in &mut spec.delegates {
        match spec.layers.iter().position(|l| l.name == d.target_layer_name) {
            Some(tidx) => d.target_layer_idx = Some(tidx),
            None => errors.push(format!(
                "{}:{}:{}: delegation error: unknown target layer '{}'",
                filename, d.loc.line, d.loc.col, d.target_layer_name
            )),
        }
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
                                "{}:{}:{}: UNHANDLED_DELEGATION: category '{}' on action '{}' was delegated from '{}' to '{}' but is never handled",
                                filename,
                                loc.line,
                                loc.col,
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
                            "{}:{}:{}: UNHANDLED_DELEGATION: event '{}' was delegated from '{}' to '{}' but has no handler in '{}'",
                            filename,
                            loc.line,
                            loc.col,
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
                    let declared = layer_or_ancestor_has_state(spec, tidx, res_name, state_name);
                    if !declared {
                        errors.push(format!(
                            "{}:{}:{}: UNHANDLED_DELEGATION: state '{}.{}' was delegated from '{}' to '{}' but is not declared in '{}'",
                            filename,
                            loc.line,
                            loc.col,
                            res_name,
                            state_name,
                            spec.layers[d.from_layer].name,
                            spec.layers[tidx].name,
                            spec.layers[tidx].name
                        ));
                    }
                }
            }
        }
    }

    // 5. Apply `refine resource` in chain order (root -> target) and verify every new state
    //    is either mapped to a parent state or delegated upward.
    let refines_res = std::mem::take(&mut spec.refine_resources);
    for &lidx in &chain {
        for rr in refines_res.iter().filter(|r| r.layer_idx == lidx) {
            let Some(ridx) = spec.resources.iter().position(|r| r.name == rr.name) else {
                errors.push(format!(
                    "{}:{}:{}: refine error: unknown resource '{}'",
                    filename, rr.loc.line, rr.loc.col, rr.name
                ));
                continue;
            };

            let parent_layer = spec.layers[lidx].parent_idx;

            // Add new states
            for st_name in &rr.added_states {
                if spec.resources[ridx].states.contains(st_name) {
                    continue;
                }
                let mapped_parent_idx = if let Some(entry) =
                    rr.state_maps.iter().find(|m| &m.child_state == st_name)
                {
                    match spec.resources[ridx]
                        .states
                        .iter()
                        .position(|s| s == &entry.parent_state)
                    {
                        Some(pidx) => Some(pidx),
                        None => {
                            errors.push(format!(
                                "{}:{}:{}: refine error: mapped parent state '{}' does not exist on '{}'",
                                filename, entry.loc.line, entry.loc.col, entry.parent_state, rr.name
                            ));
                            None
                        }
                    }
                } else {
                    // Check if explicitly delegated to parent layer
                    let delegated_up = parent_layer.map_or(false, |p| {
                        is_state_delegated(spec, lidx, p, &rr.name, st_name)
                    });
                    if !delegated_up && parent_layer.is_some() {
                        errors.push(format!(
                            "{}:{}:{}: UNMAPPED_REFINEMENT_STATE: state '{}.{}' added in layer '{}' must either `map {} -> <parent_state>` or be delegated to '{}'",
                            filename,
                            rr.loc.line,
                            rr.loc.col,
                            rr.name,
                            st_name,
                            spec.layers[lidx].name,
                            st_name,
                            spec.layers[parent_layer.unwrap()].name
                        ));
                    }
                    None
                };

                spec.resources[ridx].states.push(st_name.clone());
                spec.resources[ridx].state_layer.push(lidx);
                spec.resources[ridx].state_parent_map.push(mapped_parent_idx);
            }

            // Add new fields
            for f in &rr.added_fields {
                if !spec.resources[ridx].fields.iter().any(|ef| ef.name == f.name) {
                    spec.resources[ridx].fields.push(f.clone());
                }
            }
            // Add new indexes
            for ix in &rr.added_indexes {
                spec.resources[ridx].indexes.push(ix.clone());
            }
        }
    }

    // 6. Apply `refine action` in chain order (root -> target).
    let refines_act = std::mem::take(&mut spec.refine_actions);
    for &lidx in &chain {
        for ra in refines_act.iter().filter(|a| a.layer_idx == lidx) {
            let Some(aidx) = spec.actions.iter().position(|a| a.name == ra.name) else {
                errors.push(format!(
                    "{}:{}:{}: refine error: unknown action '{}'",
                    filename, ra.loc.line, ra.loc.col, ra.name
                ));
                continue;
            };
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

    // 8. Compute `required_faults` for each action in `target_idx`.
    //    - Bottom layer: all faults explicitly declared via `faults { ... }` on this action.
    //    - Upper layer: ONLY the faults explicitly delegated into `chain` (or handled in `chain`).
    for act in &mut spec.actions {
        if is_bottom_layer {
            act.required_faults = act.declared_faults.clone();
        } else {
            let mut req: Vec<String> = Vec::new();
            for d in &spec.delegates {
                if let Some(tidx) = d.target_layer_idx {
                    if !in_chain(tidx) {
                        continue;
                    }
                    for item in &d.items {
                        if let DelegateItem::ActionCategories {
                            action_name,
                            categories,
                            ..
                        } = item
                        {
                            if action_name == &act.name {
                                for c in categories {
                                    if let Some(fname) = c.fault_name() {
                                        if !req.iter().any(|x| x == fname) {
                                            req.push(fname.to_string());
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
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

fn layer_depth(layers: &[LayerDecl], mut idx: usize) -> usize {
    let mut d = 0;
    while let Some(p) = layers[idx].parent_idx {
        d += 1;
        idx = p;
        if d > layers.len() {
            break;
        }
    }
    d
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

fn is_state_delegated(
    spec: &Spec,
    from_layer: usize,
    target_layer: usize,
    res_name: &str,
    state_name: &str,
) -> bool {
    for d in &spec.delegates {
        if d.from_layer == from_layer && d.target_layer_idx == Some(target_layer) {
            for item in &d.items {
                if let DelegateItem::State {
                    res_name: rn,
                    state_name: sn,
                    ..
                } = item
                {
                    if rn == res_name && sn == state_name {
                        return true;
                    }
                }
            }
        }
    }
    false
}
