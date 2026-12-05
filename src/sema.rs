use crate::ast::*;

pub fn sema_check(filename: &str, spec: &mut Spec) -> Result<(), Vec<String>> {
    let names = &SourceNames::new(filename, spec);
    let mut errors = Vec::new();
    check_duplicate_names(names, spec, &mut errors);
    compute_group_closure(names, spec, &mut errors);

    /* Resolve system group memberships */
    let group_names: Vec<String> = spec.groups.iter().map(|g| g.name.clone()).collect();
    for sys in &mut spec.systems {
        sys.group_idxs.clear();
        for gname in &sys.groups {
            match group_names.iter().position(|g| g == gname) {
                Some(gidx) => sys.group_idxs.push(gidx),
                None => errors.push(fmt_err(
                    names,
                    sys.loc,
                    format!("system '{}' references unknown group '{}'", sys.name, gname),
                )),
            }
        }
    }

    /* Resolve resource initial states & field types */
    let res_names: Vec<String> = spec.resources.iter().map(|r| r.name.clone()).collect();
    for r in &mut spec.resources {
        if let Some(ref init_name) = r.initial_state {
            if spec.member_layers.state_only_below(&r.name, init_name, r.layer_idx) {
                errors.push(fmt_err(names, r.loc, lower_layer_member_error("state", init_name)));
            } else if r.states.is_empty() {
                errors.push(fmt_err(
                    names,
                    r.loc,
                    format!("initial state '{}' given for resource '{}', which has no states", init_name, r.name),
                ));
            } else {
                match r.states.iter().position(|s| s == init_name) {
                    Some(idx) => r.initial_state_idx = Some(idx),
                    None => errors.push(fmt_err(
                        names,
                        r.loc,
                        format!("initial state '{}' not declared in resource '{}'", init_name, r.name),
                    )),
                }
            }
        } else if !r.states.is_empty() {
            r.initial_state_idx = Some(0);
        }
        for f in &mut r.fields {
            resolve_type(names, f.loc, &mut f.ty, &res_names, &mut errors);
        }
        for ix in &r.indexes {
            report_duplicates(
                names,
                &format!("column in index on resource '{}'", r.name),
                ix.columns.iter().map(|c| (c.as_str(), ix.loc)),
                &mut errors,
            );
            if ix.columns.is_empty() {
                errors.push(fmt_err(
                    names,
                    ix.loc,
                    format!("index on resource '{}' must list at least one column", r.name),
                ));
            }
            for col in &ix.columns {
                let valid = col == "state" || r.fields.iter().any(|f| &f.name == col);
                if !valid {
                    errors.push(fmt_err(
                        names,
                        ix.loc,
                        format!("index on resource '{}' references unknown column '{}'", r.name, col),
                    ));
                }
            }
        }
    }

    /* Resolve relation types */
    for rel in &mut spec.relations {
        resolve_type(names, rel.loc, &mut rel.left_type, &res_names, &mut errors);
        resolve_type(names, rel.loc, &mut rel.right_type, &res_names, &mut errors);
        check_relation_param(names, rel, 1, &rel.left_type, &mut errors);
        check_relation_param(names, rel, 2, &rel.right_type, &mut errors);
    }

    /* Resolve action & event parameter types + action return types + idempotency keys */
    for act in &mut spec.actions {
        for p in &mut act.params {
            resolve_type(names, p.loc, &mut p.ty, &res_names, &mut errors);
        }
        if let Some(ref mut rt) = act.return_type {
            resolve_type(names, act.loc, rt, &res_names, &mut errors);
        }
        if let Some(ref k) = act.idempotency_key {
            if !act.params.iter().any(|p| &p.name == k) {
                errors.push(fmt_err(
                    names,
                    act.loc,
                    format!(
                        "idempotency key '{}' on action '{}' is not a declared parameter",
                        k, act.name
                    ),
                ));
            }
        }
    }
    check_http_routes(names, spec, &mut errors);
    for ev in &mut spec.events {
        for p in &mut ev.params {
            resolve_type(names, p.loc, &mut p.ty, &res_names, &mut errors);
        }
        if let Some(ref k) = ev.idempotency_key {
            if !ev.params.iter().any(|p| &p.name == k) {
                errors.push(fmt_err(
                    names,
                    ev.loc,
                    format!(
                        "idempotency key '{}' on event '{}' is not a declared parameter",
                        k, ev.name
                    ),
                ));
            }
        }
    }
    for f in &mut spec.functions {
        for p in &mut f.params {
            resolve_type(names, p.loc, &mut p.ty, &res_names, &mut errors);
        }
    }

    /* Build read-only lookup table for expression checking */
    let ctx = LookupCtx::from_spec(spec);
    check_parameter_names(names, &ctx, spec, &mut errors);

    /* Check rules */
    for rule in &mut spec.rules {
        let mut sc = Scope::new();
        let ty = check_expr(names, &ctx, &mut sc, &mut rule.body, None, &mut errors);
        if ty != ValueType::Unknown && ty != ValueType::Bool {
            errors.push(fmt_err(
                names,
                rule.loc,
                format!("rule '{}' must evaluate to bool", rule.name),
            ));
        }
    }

    /* Check liveness rules */
    for lv in &mut spec.liveness {
        if let Some(ridx) = ctx.resources.iter().position(|r| r.name == lv.res_name) {
            lv.res_idx = Some(ridx);
            let r = &ctx.resources[ridx];
            let below = |st: &str| ctx.members.state_only_below(&r.name, st, lv.layer_idx);
            for st in std::iter::once(&lv.from_state).chain(&lv.target_states).filter(|st| below(st)) {
                errors.push(fmt_err(names, lv.loc, lower_layer_member_error("state", st)));
            }
            if below(&lv.from_state) {
            } else if let Some(sidx) = r.states.iter().position(|s| s == &lv.from_state) {
                lv.from_state_idx = Some(sidx);
            } else {
                errors.push(fmt_err(
                    names,
                    lv.loc,
                    format!(
                        "liveness '{}': resource '{}' has no state '{}'",
                        lv.name, lv.res_name, lv.from_state
                    ),
                ));
            }
            for ts in &lv.target_states {
                if below(ts) {
                } else if let Some(tidx) = r.states.iter().position(|s| s == ts) {
                    lv.target_state_idxs.push(tidx);
                } else {
                    errors.push(fmt_err(
                        names,
                        lv.loc,
                        format!(
                            "liveness '{}': resource '{}' has no target state '{}'",
                            lv.name, lv.res_name, ts
                        ),
                    ));
                }
            }
        } else {
            errors.push(fmt_err(
                names,
                lv.loc,
                format!("liveness '{}': unknown resource '{}'", lv.name, lv.res_name),
            ));
        }
    }

    /* Check permissions */
    let action_sigs: Vec<(String, Vec<ValueType>)> = spec
        .actions
        .iter()
        .map(|a| (a.name.clone(), a.params.iter().map(|p| p.ty.clone()).collect()))
        .collect();

    for perm in &mut spec.permissions {
        let Some(aidx) = action_sigs.iter().position(|(n, _)| n == &perm.action_name) else {
            errors.push(fmt_err(
                names,
                perm.loc,
                format!(
                    "permission '{}' references unknown action '{}'",
                    perm.name, perm.action_name
                ),
            ));
            continue;
        };
        perm.action_idx = Some(aidx);
        let expected_params = &action_sigs[aidx].1;
        if perm.param_names.len() != expected_params.len() + 1 {
            errors.push(fmt_err(
                names,
                perm.loc,
                format!(
                    "permission '{}' expects {} params (actor + {} action params), got {}",
                    perm.name,
                    expected_params.len() + 1,
                    expected_params.len(),
                    perm.param_names.len()
                ),
            ));
            continue;
        }
        let mut sc = Scope::new();
        // Parameters carry no individual location; they are reported at the permission.
        sc.push(&perm.param_names[0], ValueType::Actor, perm.loc);
        for (i, ty) in expected_params.iter().enumerate() {
            sc.push(&perm.param_names[i + 1], ty.clone(), perm.loc);
        }
        let ty = check_expr(names, &ctx, &mut sc, &mut perm.body, None, &mut errors);
        if ty != ValueType::Unknown && ty != ValueType::Bool {
            errors.push(fmt_err(
                names,
                perm.loc,
                format!("permission '{}' must evaluate to bool", perm.name),
            ));
        }
    }

    let event_sigs: Vec<(String, Vec<ValueType>)> = spec
        .events
        .iter()
        .map(|e| (e.name.clone(), e.params.iter().map(|p| p.ty.clone()).collect()))
        .collect();
    let action_full_sigs: Vec<(String, Vec<ValueType>, Option<ValueType>)> = spec
        .actions
        .iter()
        .map(|a| {
            (
                a.name.clone(),
                a.params.iter().map(|p| p.ty.clone()).collect(),
                a.return_type.clone(),
            )
        })
        .collect();

    /* Check actions */
    for act in &mut spec.actions {
        for callee in &act.calls {
            if !action_full_sigs.iter().any(|(n, _, _)| n == callee) {
                errors.push(fmt_err(
                    names,
                    act.loc,
                    format!(
                        "action '{}' calls unknown action '{}' (not declared in this layer or an ancestor)",
                        act.name, callee
                    ),
                ));
            }
        }
        let ret_ty = act.return_type.clone();
        for br in &mut act.branches {
            if let Some(fname) = br.category.fault_name() {
                let known = act.required_faults.iter().chain(&act.declared_faults).chain(&act.delegated_faults);
                if !known.into_iter().any(|f| f == fname) {
                    errors.push(fmt_err(
                        names,
                        br.loc,
                        format!(
                            "action '{}' handles undeclared fault '{}' (declare it in `faults {{ ... }}`)",
                            act.name, fname
                        ),
                    ));
                }
            }
            for sp in &br.spawns {
                if !event_sigs.iter().any(|(n, _)| n == sp) {
                    errors.push(fmt_err(
                        names,
                        br.loc,
                        format!(
                            "action '{}' spawns unknown event '{}' (not declared in this layer or an ancestor)",
                            act.name, sp
                        ),
                    ));
                }
            }
            if !br.body.is_empty() {
                let mut sc = Scope::for_flow(br.layer_idx);
                sc.push("actor", ValueType::Actor, act.loc);
                for p in &act.params {
                    sc.push(&p.name, p.ty.clone(), p.loc);
                }
                let mut extracted_calls = Vec::new();
                let mut extracted_spawns = Vec::new();
                check_stmt_block(
                    names,
                    &ctx,
                    &action_full_sigs,
                    &event_sigs,
                    ret_ty.as_ref(),
                    &mut sc,
                    &mut br.body,
                    &mut extracted_calls,
                    &mut extracted_spawns,
                    &mut errors,
                );
                for c in extracted_calls {
                    if !act.calls.contains(&c) {
                        act.calls.push(c);
                    }
                }
                for s in extracted_spawns {
                    if !br.spawns.contains(&s) {
                        br.spawns.push(s);
                    }
                }
            }
        }
    }

    /* Check helper functions: typecheck bodies and reject recursive call cycles */
    for pol in &mut spec.policies {
        let Some(ridx) = ctx.resources.iter().position(|r| r.name == pol.res_name) else {
            errors.push(fmt_err(
                names,
                pol.loc,
                format!("unknown resource '{}' in policy", pol.res_name),
            ));
            continue;
        };
        pol.res_idx = Some(ridx);
        let r = &ctx.resources[ridx];
        for pr in &mut pol.rules {
            if pr.field != "*" && pr.field != "state" {
                if ctx.members.field_only_below(&r.name, &pr.field, pol.layer_idx) {
                    errors.push(fmt_err(names, pr.loc, lower_layer_member_error("field", &pr.field)));
                } else if !r.fields.iter().any(|(n, _)| n == &pr.field) {
                    errors.push(fmt_err(
                        names,
                        pr.loc,
                        format!("unknown field '{}' on resource '{}' in policy", pr.field, r.name),
                    ));
                }
            }
            let mut sc = Scope::for_flow(pol.layer_idx);
            sc.push("actor", ValueType::Actor, pr.loc);
            sc.push(
                "self",
                ValueType::Resource {
                    name: r.name.clone(),
                    res_idx: Some(ridx),
                },
                pr.loc,
            );
            let ty = check_expr(names, &ctx, &mut sc, &mut pr.cond, None, &mut errors);
            if ty != ValueType::Unknown && ty != ValueType::Bool {
                errors.push(fmt_err(
                    names,
                    pr.loc,
                    format!("policy rule condition on '{}.{}' must evaluate to bool", r.name, pr.field),
                ));
            }
        }
    }
    report_duplicates(names, "fn", spec.functions.iter().map(|f| (f.name.as_str(), f.loc)), &mut errors);
    for f in &mut spec.functions {
        let mut sc = Scope::for_flow(f.layer_idx);
        for p in &f.params {
            sc.push(&p.name, p.ty.clone(), p.loc);
        }
        let mut fn_calls = Vec::new();
        let mut fn_spawns = Vec::new();
        check_stmt_list(
            names,
            &ctx,
            &action_full_sigs,
            &event_sigs,
            None,
            &mut sc,
            &mut f.body,
            &mut fn_calls,
            &mut fn_spawns,
            &mut errors,
        );
    }
    check_fn_cycles(names, &spec.functions, &mut errors);

    /* Check events: resolve each `on <State>`, called actions, spawned events, and flow bodies */
    for ev in &mut spec.events {
        for callee in &ev.calls {
            if !action_full_sigs.iter().any(|(n, _, _)| n == callee) {
                errors.push(fmt_err(
                    names,
                    ev.loc,
                    format!(
                        "event '{}' calls unknown action '{}' (not declared in this layer or an ancestor)",
                        ev.name, callee
                    ),
                ));
            }
        }
        let primary_res = ev.params.iter().find_map(|p| match p.ty {
            ValueType::Resource { res_idx: Some(r), .. } => Some(r),
            _ => None,
        });
        for h in &mut ev.handlers {
            if let Some(ridx) = primary_res {
                let state_below = ctx.members.state_only_below(&ctx.resources[ridx].name, &h.state_name, ev.layer_idx);
                match ctx.resources[ridx].states.iter().position(|s| s == &h.state_name) {
                    _ if state_below => {
                        errors.push(fmt_err(names, h.loc, lower_layer_member_error("state", &h.state_name)))
                    }
                    Some(sidx) => h.state_idx = Some(sidx),
                    None => errors.push(fmt_err(
                        names,
                        h.loc,
                        format!(
                            "event '{}' references unknown state '{}' on resource '{}'",
                            ev.name, h.state_name, ctx.resources[ridx].name
                        ),
                    )),
                }
            } else {
                errors.push(fmt_err(
                    names,
                    h.loc,
                    format!("event '{}' has no resource parameter for state '{}'", ev.name, h.state_name),
                ));
            }
            for callee in &h.calls {
                if !action_full_sigs.iter().any(|(n, _, _)| n == callee) {
                    errors.push(fmt_err(
                        names,
                        h.loc,
                        format!(
                            "event '{}' calls unknown action '{}' (not declared in this layer or an ancestor)",
                            ev.name, callee
                        ),
                    ));
                }
            }
            for sp in &h.spawns {
                if !event_sigs.iter().any(|(n, _)| n == sp) {
                    errors.push(fmt_err(
                        names,
                        h.loc,
                        format!(
                            "event '{}' spawns unknown event '{}' (not declared in this layer or an ancestor)",
                            ev.name, sp
                        ),
                    ));
                }
            }
            if !h.body.is_empty() {
                let mut sc = Scope::for_flow(ev.layer_idx);
                for p in &ev.params {
                    sc.push(&p.name, p.ty.clone(), p.loc);
                }
                let mut extracted_calls = Vec::new();
                let mut extracted_spawns = Vec::new();
                check_stmt_block(
                    names,
                    &ctx,
                    &action_full_sigs,
                    &event_sigs,
                    None,
                    &mut sc,
                    &mut h.body,
                    &mut extracted_calls,
                    &mut extracted_spawns,
                    &mut errors,
                );
                for c in extracted_calls {
                    if !h.calls.contains(&c) {
                        h.calls.push(c);
                    }
                }
                for s in extracted_spawns {
                    if !h.spawns.contains(&s) {
                        h.spawns.push(s);
                    }
                }
            }
        }
    }

    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

fn fmt_err(names: &SourceNames, loc: SrcLoc, msg: String) -> String {
    format!("{}: semantic error: {}", names.at(loc), msg)
}

/// Reports every name in `items` that was already used earlier in the same list.
/// Lookups elsewhere take the first match, so a duplicate would be silently shadowed.
fn report_duplicates<'a>(
    names: &SourceNames,
    what: &str,
    items: impl IntoIterator<Item = (&'a str, SrcLoc)>,
    errors: &mut Vec<String>,
) {
    let mut seen: Vec<(&str, SrcLoc)> = Vec::new();
    for (name, loc) in items {
        match seen.iter().find(|(n, _)| *n == name) {
            Some((_, first)) => errors.push(fmt_err(
                names,
                loc,
                format!("duplicate {}: '{}' (first declared at {})", what, name, names.at(*first)),
            )),
            None => seen.push((name, loc)),
        }
    }
}

/// Names the language gives a meaning of its own: the built-in types and the acting party.
const BUILT_IN_TYPE_NAMES: [&str; 6] = ["int", "bool", "key", "string", "Actor", "actor"];

/// Systems, resources and groups share one namespace: a bare name in an expression or type
/// (`actor == A`, `x: A`, `actor in A`) must mean one thing, and `Actor` / `int` / `bool` /
/// `key` / `actor` already mean a built-in type or the acting party (`resource Actor` would
/// silently be the built-in `Actor` type in every parameter declared with it).
fn check_type_level_names(names: &SourceNames, spec: &Spec, errors: &mut Vec<String>) {
    let declared = spec
        .systems
        .iter()
        .map(|s| ("system", s.name.as_str(), s.loc))
        .chain(spec.resources.iter().map(|r| ("resource", r.name.as_str(), r.loc)))
        .chain(spec.groups.iter().map(|g| ("group", g.name.as_str(), g.loc)));
    let mut seen: Vec<(&str, &str, SrcLoc)> = Vec::new();
    for (what, name, loc) in declared {
        if BUILT_IN_TYPE_NAMES.contains(&name) {
            errors.push(fmt_err(
                names,
                loc,
                format!("{} cannot be named '{}': it is a built-in name; rename it", what, name),
            ));
        } else if let Some(&(first_what, _, first_loc)) = seen.iter().find(|(kind, n, _)| *n == name && *kind != what) {
            // Same-kind duplicates are reported by `check_duplicate_names`.
            errors.push(fmt_err(
                names,
                loc,
                format!(
                    "{} '{}' has the name of {} '{}' (declared at {}); systems, resources and groups need distinct names",
                    what,
                    name,
                    first_what,
                    name,
                    names.at(first_loc)
                ),
            ));
        }
        seen.push((what, name, loc));
    }
}

fn check_duplicate_names(names: &SourceNames, spec: &Spec, errors: &mut Vec<String>) {
    check_type_level_names(names, spec, errors);
    report_duplicates(names, "resource", spec.resources.iter().map(|r| (r.name.as_str(), r.loc)), errors);
    for r in &spec.resources {
        // States carry no individual location; report them at the resource.
        report_duplicates(
            names,
            &format!("state in resource '{}'", r.name),
            r.states.iter().map(|s| (s.as_str(), r.loc)),
            errors,
        );
        report_duplicates(
            names,
            &format!("field in resource '{}'", r.name),
            r.fields.iter().map(|f| (f.name.as_str(), f.loc)),
            errors,
        );
    }
    report_duplicates(names, "relation", spec.relations.iter().map(|r| (r.name.as_str(), r.loc)), errors);
    report_duplicates(names, "group", spec.groups.iter().map(|g| (g.name.as_str(), g.loc)), errors);
    report_duplicates(names, "rule", spec.rules.iter().map(|r| (r.name.as_str(), r.loc)), errors);
    report_duplicates(names, "liveness property", spec.liveness.iter().map(|l| (l.name.as_str(), l.loc)), errors);
    report_duplicates(names, "permission", spec.permissions.iter().map(|p| (p.name.as_str(), p.loc)), errors);
    // Action and event names are canonical (`layers::canonicalize_declared_names`), so `F`
    // after `system Pay` and `Pay.F` collide here.
    report_duplicates(names, "action", spec.actions.iter().map(|a| (a.name.as_str(), a.loc)), errors);
    report_duplicates(names, "event", spec.events.iter().map(|e| (e.name.as_str(), e.loc)), errors);
    for a in &spec.actions {
        report_duplicates(
            names,
            &format!("parameter of action '{}'", a.name),
            a.params.iter().map(|p| (p.name.as_str(), p.loc)),
            errors,
        );
    }
    for e in &spec.events {
        report_duplicates(
            names,
            &format!("parameter of event '{}'", e.name),
            e.params.iter().map(|p| (p.name.as_str(), p.loc)),
            errors,
        );
        // Only the first handler for a state would ever run.
        report_duplicates(
            names,
            &format!("handler in event '{}'", e.name),
            e.handlers.iter().map(|h| (h.state_name.as_str(), h.loc)),
            errors,
        );
    }
    for a in &spec.actions {
        let owner = format!("action '{}'", a.name);
        crate::layers::check_duplicate_branches(names, &owner, &a.branches, errors);
        crate::layers::check_fault_list(names, &owner, a.loc, &a.declared_faults, errors);
    }
    for p in &spec.permissions {
        // Parameters carry no individual location; report them at the permission.
        report_duplicates(
            names,
            &format!("parameter of permission '{}'", p.name),
            p.param_names.iter().map(|n| (n.as_str(), p.loc)),
            errors,
        );
    }
}

/// Parameters must not hide a system, a resource type or `actor` (see `reserved_name_error`).
/// A permission's first parameter is the acting party, so it alone may be called `actor`.
fn check_parameter_names(names: &SourceNames, ctx: &LookupCtx, spec: &Spec, errors: &mut Vec<String>) {
    for act in &spec.actions {
        for p in &act.params {
            let what = format!("parameter of action '{}'", act.name);
            if let Some(err) = reserved_name_error(ctx, &p.name, &what) {
                errors.push(fmt_err(names, p.loc, err));
            }
        }
    }
    for ev in &spec.events {
        for p in &ev.params {
            let what = format!("parameter of event '{}'", ev.name);
            if let Some(err) = reserved_name_error(ctx, &p.name, &what) {
                errors.push(fmt_err(names, p.loc, err));
            }
        }
    }
    for perm in &spec.permissions {
        for (position, param) in perm.param_names.iter().enumerate() {
            if position == 0 && param == "actor" {
                continue;
            }
            let what = format!("parameter of permission '{}'", perm.name);
            if let Some(err) = reserved_name_error(ctx, param, &what) {
                errors.push(fmt_err(names, perm.loc, err));
            }
        }
    }
}

/// Validates action `http <METHOD> "<path>"` bindings: allowed method, path syntax,
/// `{param}` bindings and types, and duplicate routes within the same system.
fn check_http_routes(names: &SourceNames, spec: &Spec, errors: &mut Vec<String>) {
    let mut seen_routes: Vec<(Option<usize>, String, String, String, SrcLoc)> = Vec::new();
    for act in &spec.actions {
        let (Some(method), Some(path)) = (&act.http_method, &act.http_path) else {
            continue;
        };
        let method_ok = matches!(method.as_str(), "GET" | "POST" | "PUT" | "PATCH" | "DELETE");
        if !method_ok {
            errors.push(fmt_err(
                names,
                act.loc,
                format!(
                    "action '{}' has unsupported HTTP method '{}' (expected GET, POST, PUT, PATCH, or DELETE)",
                    act.name, method
                ),
            ));
        }
        if !path.starts_with('/') {
            errors.push(fmt_err(
                names,
                act.loc,
                format!("HTTP path '{}' on action '{}' must start with '/'", path, act.name),
            ));
            continue;
        }
        if path.chars().any(|c| c.is_control() || c.is_whitespace() || c == '\\' || c == '"') {
            errors.push(fmt_err(
                names,
                act.loc,
                format!(
                    "HTTP path '{}' on action '{}' must not contain whitespace, quotes, backslashes, or control characters",
                    path, act.name
                ),
            ));
            continue;
        }

        let mut norm_path = String::new();
        let mut seen_placeholders: Vec<String> = Vec::new();
        let mut braces_ok = true;
        let mut chars = path.chars().peekable();
        while let Some(ch) = chars.next() {
            if ch == '}' {
                braces_ok = false;
                break;
            }
            if ch != '{' {
                norm_path.push(ch);
                continue;
            }
            let mut pname = String::new();
            let mut closed = false;
            for inner in chars.by_ref() {
                if inner == '{' {
                    braces_ok = false;
                    break;
                }
                if inner == '}' {
                    closed = true;
                    break;
                }
                pname.push(inner);
            }
            if !braces_ok || !closed {
                braces_ok = false;
                break;
            }
            norm_path.push_str("{}");
            if pname.is_empty() {
                errors.push(fmt_err(
                    names,
                    act.loc,
                    format!("HTTP path '{}' on action '{}' has an empty '{{}}' parameter placeholder", path, act.name),
                ));
                continue;
            }
            if crate::validate::identifier("HTTP path parameter", &pname).is_err() {
                errors.push(fmt_err(
                    names,
                    act.loc,
                    format!("HTTP path parameter '{{{}}}' on action '{}' is not a valid identifier", pname, act.name),
                ));
                continue;
            }
            if seen_placeholders.contains(&pname) {
                errors.push(fmt_err(
                    names,
                    act.loc,
                    format!("duplicate HTTP path parameter '{{{}}}' on action '{}'", pname, act.name),
                ));
            } else {
                seen_placeholders.push(pname.clone());
            }
            match act.params.iter().find(|p| p.name == pname) {
                None => errors.push(fmt_err(
                    names,
                    act.loc,
                    format!(
                        "HTTP path parameter '{{{}}}' on action '{}' is not a declared parameter",
                        pname, act.name
                    ),
                )),
                Some(p) if p.ty == ValueType::Bool => errors.push(fmt_err(
                    names,
                    act.loc,
                    format!(
                        "HTTP path parameter '{{{}}}' on action '{}' cannot have type 'bool' (expected int, key, Actor, or a resource type)",
                        pname, act.name
                    ),
                )),
                Some(_) => {}
            }
        }

        if !braces_ok {
            errors.push(fmt_err(
                names,
                act.loc,
                format!("HTTP path '{}' on action '{}' has unbalanced '{{...}}' braces", path, act.name),
            ));
            continue;
        }

        if method_ok {
            if let Some((_, _, _, prev_act, prev_loc)) = seen_routes
                .iter()
                .find(|(sys, m, np, _, _)| *sys == act.system_idx && m == method && np == &norm_path)
            {
                errors.push(fmt_err(
                    names,
                    act.loc,
                    format!(
                        "duplicate HTTP route `{} \"{}\"` on action '{}' (conflicts with action '{}' at {})",
                        method,
                        path,
                        act.name,
                        prev_act,
                        names.at(*prev_loc)
                    ),
                ));
            } else {
                seen_routes.push((act.system_idx, method.clone(), norm_path, act.name.clone(), act.loc));
            }
        }
    }
}

fn resolve_type(
    names: &SourceNames,
    loc: SrcLoc,
    ty: &mut ValueType,
    res_names: &[String],
    errors: &mut Vec<String>,
) {
    if let ValueType::Resource { name, res_idx } | ValueType::List { name, res_idx } = ty {
        match res_names.iter().position(|n| n == name) {
            Some(idx) => *res_idx = Some(idx),
            None => {
                errors.push(fmt_err(
                    names,
                    loc,
                    format!("unknown resource type '{}'", name),
                ));
                *ty = ValueType::Unknown;
            }
        }
    }
}

/// The verifier models a relation as a boolean matrix over row slots (resource parameters)
/// and actor slots (`Actor`), so only those types can be relation parameters; an `int` or
/// `bool` argument has no slot to index.
fn check_relation_param(
    names: &SourceNames,
    rel: &RelationDecl,
    position: usize,
    ty: &ValueType,
    errors: &mut Vec<String>,
) {
    let scalar_name = match ty {
        ValueType::Int => "int",
        ValueType::Bool => "bool",
        ValueType::Key => "key",
        ValueType::List { .. } => "list",
        // Unknown was already reported by `resolve_type`; State cannot be written as a type.
        ValueType::Actor | ValueType::Resource { .. } | ValueType::Unknown | ValueType::State { .. } => return,
    };
    errors.push(fmt_err(
        names,
        rel.loc,
        format!(
            "relation '{}' parameter {} must be a resource type or Actor, not {}",
            rel.name, position, scalar_name
        ),
    ));
}

/// Most groups a spec may declare. The group closure is an n×n table (and the verifier
/// adds membership axioms per pair), so a huge hierarchy would stall `load` and the studio.
const MAX_GROUPS: usize = 1024;

/// Fills `spec.group_closure[i][j]` = group `i` is `j` or (transitively) inside `j`, and
/// reports unknown parent groups and cycles. One breadth-first walk up the parent links per
/// group: O(groups × (groups + links)), so a long `group gK in gK+1` chain stays fast.
fn compute_group_closure(names: &SourceNames, spec: &mut Spec, errors: &mut Vec<String>) {
    let n = spec.groups.len();
    if n > MAX_GROUPS {
        errors.push(fmt_err(
            names,
            spec.groups[MAX_GROUPS].loc,
            format!("too many groups: {} declared, at most {} are supported", n, MAX_GROUPS),
        ));
        spec.group_closure = Vec::new();
        return;
    }
    // The first group of a name wins, like every other lookup (duplicates are errors).
    let mut index_of: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
    for (i, g) in spec.groups.iter().enumerate() {
        index_of.entry(g.name.as_str()).or_insert(i);
    }
    let mut parent_idxs: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, g) in spec.groups.iter().enumerate() {
        for parent in &g.parents {
            match index_of.get(parent.as_str()) {
                Some(&pidx) => parent_idxs[i].push(pidx),
                None => errors.push(fmt_err(names, g.loc, format!("unknown parent group '{}'", parent))),
            }
        }
    }

    let mut closure = vec![vec![false; n]; n];
    let mut queue: Vec<usize> = Vec::new();
    for (start, reachable) in closure.iter_mut().enumerate() {
        reachable[start] = true;
        queue.clear();
        queue.push(start);
        while let Some(g) = queue.pop() {
            for &p in &parent_idxs[g] {
                if !reachable[p] {
                    reachable[p] = true;
                    queue.push(p);
                }
            }
        }
    }
    // One error per group on a cycle (not one per pair: a 1,000-group ring would print
    // half a million).
    for i in 0..n {
        if let Some(j) = ((i + 1)..n).find(|&j| closure[i][j] && closure[j][i]) {
            errors.push(fmt_err(
                names,
                spec.groups[i].loc,
                format!(
                    "group hierarchy cycle detected between '{}' and '{}'",
                    spec.groups[i].name, spec.groups[j].name
                ),
            ));
        }
    }
    spec.group_closure = closure;
}

struct LookupRes {
    name: String,
    states: Vec<String>,
    fields: Vec<(String, ValueType)>,
}

struct LookupRel {
    name: String,
    left: ValueType,
    right: ValueType,
}

struct LookupCtx {
    groups: Vec<String>,
    systems: Vec<String>,
    resources: Vec<LookupRes>,
    relations: Vec<LookupRel>,
    functions: Vec<(String, Vec<ValueType>)>,
    /// Which layers declare each field and state (writer-layer rule, see `MemberLayers`).
    members: MemberLayers,
}

impl LookupCtx {
    fn from_spec(spec: &Spec) -> Self {
        Self {
            groups: spec.groups.iter().map(|g| g.name.clone()).collect(),
            systems: spec.systems.iter().map(|s| s.name.clone()).collect(),
            resources: spec
                .resources
                .iter()
                .map(|r| LookupRes {
                    name: r.name.clone(),
                    states: r.states.clone(),
                    fields: r
                        .fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone()))
                        .collect(),
                })
                .collect(),
            relations: spec
                .relations
                .iter()
                .map(|r| LookupRel {
                    name: r.name.clone(),
                    left: r.left_type.clone(),
                    right: r.right_type.clone(),
                })
                .collect(),
            functions: spec
                .functions
                .iter()
                .map(|f| (f.name.clone(), f.params.iter().map(|p| p.ty.clone()).collect()))
                .collect(),
            members: spec.member_layers.clone(),
        }
    }
}

/// Deepest allowed nesting of `forall`/`exists`. The verifier instantiates each quantifier
/// once per row in scope, so cost grows as scope^depth (8^4 rows at the largest scope);
/// deeper nesting makes verification take minutes instead of failing fast.
const MAX_QUANTIFIER_DEPTH: usize = 4;

struct ScopeItem {
    name: String,
    ty: ValueType,
    /// Where the name was bound, for errors that point at both bindings.
    loc: SrcLoc,
}

struct Scope {
    items: Vec<ScopeItem>,
    /// Number of quantifiers enclosing the expression being checked.
    quantifier_depth: usize,
    /// Inside an action branch or event handler: every name bound anywhere in the flow so
    /// far, including bindings whose block has ended. The verifier resolves a flow's
    /// variables through one flat per-flow list, so a `t` reused in a sibling block would be
    /// taken for the first `t` (hiding deadlocks and races on the second one).
    flow_bindings: Option<Vec<(String, SrcLoc)>>,
    /// The layer that wrote the flow body being checked (its statements name fields too).
    writer: usize,
}

impl Scope {
    /// A scope for a rule or permission body.
    fn new() -> Self {
        Self {
            items: Vec::new(),
            quantifier_depth: 0,
            flow_bindings: None,
            writer: 0,
        }
    }

    /// A scope for one action branch or event handler body.
    fn for_flow(writer: usize) -> Self {
        Self {
            flow_bindings: Some(Vec::new()),
            writer,
            ..Self::new()
        }
    }

    /// Adds a name the language itself provides (parameters, `actor`); their names were
    /// checked where they are declared.
    fn push(&mut self, name: &str, ty: ValueType, loc: SrcLoc) {
        if let Some(flow) = &mut self.flow_bindings {
            flow.push((name.to_string(), loc));
        }
        self.items.push(ScopeItem {
            name: name.to_string(),
            ty,
            loc,
        });
    }

    /// Binds a variable introduced by a statement or quantifier. Rebinding a name already in
    /// scope (a parameter, `actor`, an earlier `let`, a loop or quantifier variable), reusing
    /// a name bound earlier in the same flow, or naming a variable like a system or resource
    /// type is an error: the verifier tracks rows, locks and writes by variable name, so a
    /// shadowed `a` inside `tx locks(a)` would pass for the locked row while naming another one.
    fn bind(
        &mut self,
        names: &SourceNames,
        ctx: &LookupCtx,
        loc: SrcLoc,
        name: &str,
        ty: ValueType,
        errors: &mut Vec<String>,
    ) {
        if let Some(first) = self.items.iter().rev().find(|item| item.name == name) {
            errors.push(fmt_err(
                names,
                loc,
                format!(
                    "'{}' is already defined in this scope (at {}); use a different name instead of shadowing it",
                    name,
                    names.at(first.loc)
                ),
            ));
        } else if let Some((_, first_loc)) =
            self.flow_bindings.as_ref().and_then(|flow| flow.iter().find(|(n, _)| n == name))
        {
            errors.push(fmt_err(
                names,
                loc,
                format!(
                    "'{}' is already bound earlier in this flow (at {}); every variable in an action branch or event handler needs its own name",
                    name,
                    names.at(*first_loc)
                ),
            ));
        } else if let Some(err) = reserved_name_error(ctx, name, "variable") {
            errors.push(fmt_err(names, loc, err));
        }
        self.push(name, ty, loc);
    }

    fn lookup(&self, name: &str) -> Option<&ValueType> {
        self.items.iter().rev().find(|item| item.name == name).map(|item| &item.ty)
    }

    /// Ends the scopes opened since `len` items were bound.
    fn truncate(&mut self, len: usize) {
        self.items.truncate(len);
    }
}

/// Why `name` cannot name a variable or parameter (`what`), if it can't: a system or resource
/// type name would be shadowed by the variable (`actor == Pay`, `tx locks(A)` would silently
/// mean the variable), and `actor` is the acting party of every action.
fn reserved_name_error(ctx: &LookupCtx, name: &str, what: &str) -> Option<String> {
    if name == "actor" {
        Some(format!("{} cannot be named 'actor': it is reserved for the acting party", what))
    } else if ctx.systems.iter().any(|s| s == name) {
        Some(format!("{} '{}' has the name of system '{}'; rename it", what, name, name))
    } else if ctx.resources.iter().any(|r| r.name == name) {
        Some(format!("{} '{}' has the name of resource type '{}'; rename it", what, name, name))
    } else {
        None
    }
}

fn check_expr(
    names: &SourceNames,
    ctx: &LookupCtx,
    sc: &mut Scope,
    expr: &mut Expr,
    expected_state_res: Option<usize>,
    errors: &mut Vec<String>,
) -> ValueType {
    let loc = expr.loc;
    let writer = expr.origin_layer;
    let ty = match &mut expr.kind {
        ExprKind::IntLit(_) => ValueType::Int,
        ExprKind::BoolLit(_) => ValueType::Bool,
        ExprKind::Ident {
            name,
            state_res_idx,
            state_val_idx,
            system_idx,
        } => {
            // Variables shadow everything. Where a state of a known resource is expected,
            // its state literals come next: `d.state == Review` means the state even when a
            // `system Review` exists (a system there would be a type error anyway).
            let hinted_state = expected_state_res
                .and_then(|ridx| ctx.resources[ridx].states.iter().position(|s| s == name).map(|sidx| (ridx, sidx)));
            // The verifier reads these resolutions first, so clear any left by an earlier
            // check of the same tree (`optimize` re-checks rewritten specs).
            *state_res_idx = None;
            *state_val_idx = None;
            *system_idx = None;
            // A state or system only a lower layer declares is no state/system in the writer's view.
            let state_below = |ridx: usize| ctx.members.state_only_below(&ctx.resources[ridx].name, name, writer);
            let sys_below = ctx.members.system_only_below(name, writer);
            if let Some(t) = sc.lookup(name) {
                t.clone()
            } else if expected_state_res.is_some_and(state_below) {
                errors.push(fmt_err(names, loc, lower_layer_member_error("state", name)));
                ValueType::Unknown
            } else if let Some((ridx, sidx)) = hinted_state {
                *state_res_idx = Some(ridx);
                *state_val_idx = Some(sidx);
                ValueType::State { res_idx: ridx }
            } else if !sys_below && ctx.systems.iter().any(|s| s == name) {
                *system_idx = ctx.systems.iter().position(|s| s == name);
                ValueType::Actor
            } else if expected_state_res.is_some() {
                if sys_below {
                    errors.push(fmt_err(names, loc, lower_layer_member_error("system", name)));
                } else {
                    errors.push(fmt_err(names, loc, format!("undefined identifier '{}'", name)));
                }
                ValueType::Unknown
            } else {
                let mut found = Vec::new();
                for (ridx, r) in ctx.resources.iter().enumerate() {
                    if let Some(sidx) = r.states.iter().position(|s| s == name) {
                        if !state_below(ridx) {
                            found.push((ridx, sidx));
                        }
                    }
                }
                if found.is_empty() && (0..ctx.resources.len()).any(state_below) {
                    errors.push(fmt_err(names, loc, lower_layer_member_error("state", name)));
                    ValueType::Unknown
                } else if found.len() == 1 {
                    let (ridx, sidx) = found[0];
                    *state_res_idx = Some(ridx);
                    *state_val_idx = Some(sidx);
                    ValueType::State { res_idx: ridx }
                } else if found.len() > 1 {
                    errors.push(fmt_err(names, loc, format!("ambiguous state literal '{}'", name)));
                    ValueType::Unknown
                } else if sys_below {
                    errors.push(fmt_err(names, loc, lower_layer_member_error("system", name)));
                    ValueType::Unknown
                } else {
                    errors.push(fmt_err(names, loc, format!("undefined identifier '{}'", name)));
                    ValueType::Unknown
                }
            }
        }
        ExprKind::Field {
            target,
            field,
            res_idx,
            field_idx,
        } => {
            let tgt_ty = check_expr(names, ctx, sc, target, None, errors);
            match tgt_ty {
                ValueType::Resource {
                    res_idx: Some(ridx),
                    ..
                } => {
                    *res_idx = Some(ridx);
                    let r = &ctx.resources[ridx];
                    if field == "state" {
                        if r.states.is_empty() {
                            errors.push(fmt_err(
                                names,
                                loc,
                                format!("resource '{}' has no states", r.name),
                            ));
                            ValueType::Unknown
                        } else {
                            *field_idx = None;
                            ValueType::State { res_idx: ridx }
                        }
                    } else if ctx.members.field_only_below(&r.name, field, writer) {
                        errors.push(fmt_err(names, loc, lower_layer_member_error("field", field)));
                        ValueType::Unknown
                    } else if let Some(fidx) = r.fields.iter().position(|(n, _)| n == field) {
                        *field_idx = Some(fidx);
                        r.fields[fidx].1.clone()
                    } else {
                        errors.push(fmt_err(
                            names,
                            loc,
                            format!("resource '{}' has no field '{}'", r.name, field),
                        ));
                        ValueType::Unknown
                    }
                }
                ValueType::Unknown => ValueType::Unknown,
                _ => {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("field access '.{}' requires a resource value", field),
                    ));
                    ValueType::Unknown
                }
            }
        }
        ExprKind::RelCall {
            name,
            arg0,
            arg1,
            rel_idx,
        } => {
            if let Some(ridx) = ctx.relations.iter().position(|r| &r.name == name) {
                *rel_idx = Some(ridx);
                let t0 = check_expr(names, ctx, sc, arg0, None, errors);
                let t1 = check_expr(names, ctx, sc, arg1, None, errors);
                if t0 != ValueType::Unknown && t0 != ctx.relations[ridx].left {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("first argument to relation '{}' has wrong type", name),
                    ));
                }
                if t1 != ValueType::Unknown && t1 != ctx.relations[ridx].right {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("second argument to relation '{}' has wrong type", name),
                    ));
                }
                ValueType::Bool
            } else {
                errors.push(fmt_err(names, loc, format!("unknown relation '{}'", name)));
                ValueType::Unknown
            }
        }
        ExprKind::InGroup {
            actor,
            group_name,
            group_idx,
        } => {
            let at = check_expr(names, ctx, sc, actor, None, errors);
            if at != ValueType::Unknown && at != ValueType::Actor {
                errors.push(fmt_err(
                    names,
                    loc,
                    "left side of 'in' must be an Actor".to_string(),
                ));
            }
            match ctx.groups.iter().position(|g| g == group_name) {
                Some(gidx) => *group_idx = Some(gidx),
                None => errors.push(fmt_err(
                    names,
                    loc,
                    format!("unknown group '{}'", group_name),
                )),
            }
            ValueType::Bool
        }
        ExprKind::Unary { op, operand } => {
            let t = check_expr(names, ctx, sc, operand, None, errors);
            match op {
                UnaryOp::Not => {
                    if t != ValueType::Unknown && t != ValueType::Bool {
                        errors.push(fmt_err(names, loc, "'!' requires a bool operand".to_string()));
                    }
                    ValueType::Bool
                }
                UnaryOp::Neg => {
                    if t != ValueType::Unknown && t != ValueType::Int {
                        errors.push(fmt_err(names, loc, "unary '-' requires an int operand".to_string()));
                    }
                    ValueType::Int
                }
            }
        }
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::Eq | BinaryOp::Neq => {
                // A bare state literal takes its resource from the other side, so check the
                // other side first when the literal is on the left (`Active == a.state`).
                let (lt, rt) = if is_bare_name(sc, lhs) {
                    let rt = check_expr(names, ctx, sc, rhs, None, errors);
                    let lt = check_expr(names, ctx, sc, lhs, state_hint(&rt), errors);
                    (lt, rt)
                } else {
                    let lt = check_expr(names, ctx, sc, lhs, None, errors);
                    let rt = check_expr(names, ctx, sc, rhs, state_hint(&lt), errors);
                    (lt, rt)
                };
                if lt != ValueType::Unknown && rt != ValueType::Unknown && lt != rt {
                    errors.push(fmt_err(
                        names,
                        loc,
                        "incompatible types in equality comparison".to_string(),
                    ));
                }
                ValueType::Bool
            }
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                let lt = check_expr(names, ctx, sc, lhs, None, errors);
                let rt = check_expr(names, ctx, sc, rhs, None, errors);
                if (lt != ValueType::Unknown && lt != ValueType::Int)
                    || (rt != ValueType::Unknown && rt != ValueType::Int)
                {
                    errors.push(fmt_err(
                        names,
                        loc,
                        "arithmetic operator requires int operands".to_string(),
                    ));
                }
                // The verifier works in linear integer arithmetic (QF_LIA).
                if *op == BinaryOp::Mul && !is_constant_int(lhs) && !is_constant_int(rhs) {
                    errors.push(fmt_err(
                        names,
                        loc,
                        "multiplication requires at least one constant operand (non-linear arithmetic is not supported)"
                            .to_string(),
                    ));
                }
                ValueType::Int
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let lt = check_expr(names, ctx, sc, lhs, None, errors);
                let rt = check_expr(names, ctx, sc, rhs, None, errors);
                if (lt != ValueType::Unknown && lt != ValueType::Int)
                    || (rt != ValueType::Unknown && rt != ValueType::Int)
                {
                    errors.push(fmt_err(
                        names,
                        loc,
                        "comparison operator requires int operands".to_string(),
                    ));
                }
                ValueType::Bool
            }
            BinaryOp::And | BinaryOp::Or | BinaryOp::Implies => {
                let lt = check_expr(names, ctx, sc, lhs, None, errors);
                let rt = check_expr(names, ctx, sc, rhs, None, errors);
                if (lt != ValueType::Unknown && lt != ValueType::Bool)
                    || (rt != ValueType::Unknown && rt != ValueType::Bool)
                {
                    errors.push(fmt_err(
                        names,
                        loc,
                        "logical operator requires bool operands".to_string(),
                    ));
                }
                ValueType::Bool
            }
        },
        ExprKind::Quant {
            var_name,
            res_name,
            res_idx,
            body,
            ..
        } => {
            if sc.quantifier_depth >= MAX_QUANTIFIER_DEPTH {
                errors.push(fmt_err(
                    names,
                    loc,
                    format!(
                        "quantifiers nested too deeply (limit {}): verification cost grows exponentially with depth",
                        MAX_QUANTIFIER_DEPTH
                    ),
                ));
                // Report once per too-deep chain instead of once per extra level.
                return ValueType::Unknown;
            }
            if let Some(ridx) = ctx.resources.iter().position(|r| &r.name == res_name) {
                *res_idx = Some(ridx);
                let saved = sc.items.len();
                sc.bind(
                    names,
                    ctx,
                    loc,
                    var_name,
                    ValueType::Resource {
                        name: res_name.clone(),
                        res_idx: Some(ridx),
                    },
                    errors,
                );
                sc.quantifier_depth += 1;
                let bt = check_expr(names, ctx, sc, body, None, errors);
                sc.quantifier_depth -= 1;
                sc.truncate(saved);
                if bt != ValueType::Unknown && bt != ValueType::Bool {
                    errors.push(fmt_err(
                        names,
                        loc,
                        "quantifier body must be a bool expression".to_string(),
                    ));
                }
                ValueType::Bool
            } else {
                errors.push(fmt_err(
                    names,
                    loc,
                    format!("unknown resource '{}' in quantifier", res_name),
                ));
                ValueType::Unknown
            }
        }
    };
    expr.ty = ty.clone();
    ty
}

/// The resource whose state literals are valid next to a value of type `ty`.
fn state_hint(ty: &ValueType) -> Option<usize> {
    match ty {
        ValueType::State { res_idx } => Some(*res_idx),
        _ => None,
    }
}

/// True for an identifier that is not a variable in scope, i.e. a state literal or a system
/// name. A state literal takes its resource from the other side of a comparison, and that
/// context also decides between a state and a system of the same name.
fn is_bare_name(sc: &Scope, expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Ident { name, .. } => sc.lookup(name).is_none(),
        _ => false,
    }
}

/// True for integer expressions built only from literals, e.g. `3`, `-2`, `(4 + 1) * 2`.
fn is_constant_int(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::IntLit(_) => true,
        ExprKind::Unary { op: UnaryOp::Neg, operand } => is_constant_int(operand),
        ExprKind::Binary { op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul, lhs, rhs } => {
            is_constant_int(lhs) && is_constant_int(rhs)
        }
        _ => false,
    }
}

/// Checks a call/spawn argument list against the callee's parameter types.
/// The bare `call X` / `spawn X` shorthand (no parentheses) leaves the arguments unspecified.
#[allow(clippy::too_many_arguments)]
fn check_call_args(
    names: &SourceNames,
    ctx: &LookupCtx,
    sc: &mut Scope,
    what: &str,
    callee: &str,
    loc: SrcLoc,
    param_tys: &[ValueType],
    args: &mut [Expr],
    has_arg_list: bool,
    errors: &mut Vec<String>,
) {
    if has_arg_list && args.len() != param_tys.len() {
        errors.push(fmt_err(
            names,
            loc,
            format!("{} '{}' expects {} arg(s), got {}", what, callee, param_tys.len(), args.len()),
        ));
    }
    for (i, arg) in args.iter_mut().enumerate() {
        let at = check_expr(names, ctx, sc, arg, None, errors);
        if let Some(pt) = param_tys.get(i) {
            if at != ValueType::Unknown && &at != pt {
                errors.push(fmt_err(
                    names,
                    arg.loc,
                    format!("argument {} to {} '{}' has wrong type", i + 1, what, callee),
                ));
            }
        }
    }
}

/// Validates `query R by(col == value, ...)`: every column exists and every compared value
/// has the column's type.
#[allow(clippy::too_many_arguments)]
fn check_query_filters(
    names: &SourceNames,
    ctx: &LookupCtx,
    sc: &mut Scope,
    what: &str,
    ridx: usize,
    loc: SrcLoc,
    filter_cols: &[String],
    filter_values: &mut [Option<Expr>],
    errors: &mut Vec<String>,
) {
    let r = &ctx.resources[ridx];
    for (i, col) in filter_cols.iter().enumerate() {
        if ctx.members.field_only_below(&r.name, col, sc.writer) {
            errors.push(fmt_err(names, loc, lower_layer_member_error("field", col)));
            continue;
        }
        let col_ty = if col == "state" {
            Some(ValueType::State { res_idx: ridx })
        } else {
            r.fields.iter().find(|(n, _)| n == col).map(|(_, t)| t.clone())
        };
        let Some(col_ty) = col_ty else {
            errors.push(fmt_err(
                names,
                loc,
                format!("{} on '{}' filters by unknown column '{}'", what, r.name, col),
            ));
            continue;
        };
        let Some(Some(value)) = filter_values.get_mut(i) else {
            continue;
        };
        let state_hint = if col == "state" { Some(ridx) } else { None };
        let vt = check_expr(names, ctx, sc, value, state_hint, errors);
        if vt != ValueType::Unknown && vt != col_ty {
            errors.push(fmt_err(
                names,
                value.loc,
                format!("{} on '{}' compares column '{}' with a value of the wrong type", what, r.name, col),
            ));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_stmt_block(
    names: &SourceNames,
    ctx: &LookupCtx,
    actions: &[(String, Vec<ValueType>, Option<ValueType>)],
    events: &[(String, Vec<ValueType>)],
    expected_return: Option<&ValueType>,
    sc: &mut Scope,
    stmts: &mut [Stmt],
    out_calls: &mut Vec<String>,
    out_spawns: &mut Vec<String>,
    errors: &mut Vec<String>,
) {
    let saved = sc.items.len();
    check_stmt_list(
        names, ctx, actions, events, expected_return, sc, stmts,
        out_calls, out_spawns, errors,
    );
    sc.truncate(saved);
}

#[allow(clippy::too_many_arguments)]
fn check_stmt_list(
    names: &SourceNames,
    ctx: &LookupCtx,
    actions: &[(String, Vec<ValueType>, Option<ValueType>)],
    events: &[(String, Vec<ValueType>)],
    expected_return: Option<&ValueType>,
    sc: &mut Scope,
    stmts: &mut [Stmt],
    out_calls: &mut Vec<String>,
    out_spawns: &mut Vec<String>,
    errors: &mut Vec<String>,
) {
    for st in stmts {
        let loc = st.loc;
        match &mut st.kind {
            StmtKind::LetCall {
                var_name,
                callee,
                args,
                has_arg_list,
                handlers,
                ..
            } => {
                out_calls.push(callee.clone());
                if let Some((_, param_tys, ret_ty)) = actions.iter().find(|(n, _, _)| n == callee) {
                    check_call_args(names, ctx, sc, "call", callee, loc, param_tys, args, *has_arg_list, errors);
                    for h in handlers.iter_mut() {
                        let saved = sc.items.len();
                        check_stmt_list(names, ctx, actions, events, expected_return, sc, &mut h.body, out_calls, out_spawns, errors);
                        sc.truncate(saved);
                    }
                    match ret_ty {
                        Some(rt) => sc.bind(names, ctx, loc, var_name, rt.clone(), errors),
                        None => {
                            errors.push(fmt_err(
                                names,
                                loc,
                                format!("cannot bind response of '{}' because it has no return type (`-> Type`)", callee),
                            ));
                            sc.bind(names, ctx, loc, var_name, ValueType::Unknown, errors);
                        }
                    }
                } else {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("unknown action '{}' in call", callee),
                    ));
                    sc.bind(names, ctx, loc, var_name, ValueType::Unknown, errors);
                }
            }
            StmtKind::Call { callee, args, has_arg_list, handlers, .. } => {
                out_calls.push(callee.clone());
                if let Some((_, param_tys, _)) = actions.iter().find(|(n, _, _)| n == callee) {
                    check_call_args(names, ctx, sc, "call", callee, loc, param_tys, args, *has_arg_list, errors);
                } else {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("unknown action '{}' in call", callee),
                    ));
                }
                for h in handlers.iter_mut() {
                    let saved = sc.items.len();
                    check_stmt_list(names, ctx, actions, events, expected_return, sc, &mut h.body, out_calls, out_spawns, errors);
                    sc.truncate(saved);
                }
            }
            StmtKind::FnCall { name, args } => {
                if let Some((_, param_tys)) = ctx.functions.iter().find(|(n, _)| n == name) {
                    check_call_args(names, ctx, sc, "fn", name, loc, param_tys, args, true, errors);
                } else {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("unknown function '{}' in call", name),
                    ));
                }
            }
            StmtKind::Spawn { event_name, args, has_arg_list } => {
                out_spawns.push(event_name.clone());
                if let Some((_, param_tys)) = events.iter().find(|(n, _)| n == event_name) {
                    check_call_args(names, ctx, sc, "spawn", event_name, loc, param_tys, args, *has_arg_list, errors);
                } else {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("unknown event '{}' in spawn", event_name),
                    ));
                }
            }
            StmtKind::Assign {
                target_name,
                field_name,
                value,
            } => {
                let Some(ValueType::Resource {
                    res_idx: Some(ridx),
                    ..
                }) = sc.lookup(target_name).cloned()
                else {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("assignment target '{}' is not a resource variable", target_name),
                    ));
                    continue;
                };
                let r = &ctx.resources[ridx];
                if field_name == "state" {
                    let vt = check_expr(names, ctx, sc, value, Some(ridx), errors);
                    if vt != ValueType::Unknown && vt != (ValueType::State { res_idx: ridx }) {
                        errors.push(fmt_err(
                            names,
                            loc,
                            format!("invalid state assigned to '{}.state'", target_name),
                        ));
                    }
                } else if ctx.members.field_only_below(&r.name, field_name, sc.writer) {
                    errors.push(fmt_err(names, loc, lower_layer_member_error("field", field_name)));
                } else if let Some(fidx) = r.fields.iter().position(|(n, _)| n == field_name) {
                    let vt = check_expr(names, ctx, sc, value, None, errors);
                    if vt != ValueType::Unknown && vt != r.fields[fidx].1 {
                        errors.push(fmt_err(
                            names,
                            loc,
                            format!("type mismatch assigning to '{}.{}'", target_name, field_name),
                        ));
                    }
                } else {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("resource '{}' has no field '{}'", r.name, field_name),
                    ));
                }
            }
            StmtKind::Create {
                var_name,
                res_name,
                fields,
            }
            | StmtKind::Upsert {
                var_name,
                res_name,
                fields,
            } => {
                // A repeated initializer would silently override the first one.
                report_duplicates(
                    names,
                    &format!("field initializer in '{}'", res_name),
                    fields.iter().map(|(f, val)| (f.as_str(), val.loc)),
                    errors,
                );
                if let Some(ridx) = ctx.resources.iter().position(|r| r.name == *res_name) {
                    let r = &ctx.resources[ridx];
                    for (fname, val) in fields.iter_mut() {
                        if fname == "state" {
                            let vt = check_expr(names, ctx, sc, val, Some(ridx), errors);
                            if vt != ValueType::Unknown && vt != (ValueType::State { res_idx: ridx }) {
                                errors.push(fmt_err(
                                    names,
                                    val.loc,
                                    format!("invalid state in create '{}' initializer", res_name),
                                ));
                            }
                        } else if ctx.members.field_only_below(&r.name, fname, sc.writer) {
                            errors.push(fmt_err(names, val.loc, lower_layer_member_error("field", fname)));
                        } else if let Some(fidx) = r.fields.iter().position(|(n, _)| n == fname) {
                            let vt = check_expr(names, ctx, sc, val, None, errors);
                            if vt != ValueType::Unknown && vt != r.fields[fidx].1 {
                                errors.push(fmt_err(
                                    names,
                                    val.loc,
                                    format!("type mismatch for field '{}' in create '{}'", fname, res_name),
                                ));
                            }
                        } else {
                            errors.push(fmt_err(
                                names,
                                val.loc,
                                format!("resource '{}' has no field '{}'", res_name, fname),
                            ));
                        }
                    }
                    if let Some(v) = var_name {
                        sc.bind(
                            names,
                            ctx,
                            loc,
                            v,
                            ValueType::Resource {
                                name: res_name.clone(),
                                res_idx: Some(ridx),
                            },
                            errors,
                        );
                    }
                } else {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("unknown resource '{}' in create statement", res_name),
                    ));
                    if let Some(v) = var_name {
                        sc.bind(names, ctx, loc, v, ValueType::Unknown, errors);
                    }
                }
            }
            StmtKind::Delete { target_name, by_key } => {
                if let Some(ref mut kexpr) = by_key {
                    if !ctx.resources.iter().any(|r| r.name == *target_name) {
                        errors.push(fmt_err(
                            names,
                            loc,
                            format!("unknown resource '{}' in `delete ... by(...)`", target_name),
                        ));
                    }
                    // The key is an opaque primary-key value; anything else names no row.
                    let key_ty = check_expr(names, ctx, sc, kexpr, None, errors);
                    if !matches!(key_ty, ValueType::Unknown | ValueType::Key | ValueType::Int) {
                        errors.push(fmt_err(
                            names,
                            kexpr.loc,
                            format!("`delete {} by(...)` needs a key or int value", target_name),
                        ));
                    }
                } else if !matches!(sc.lookup(target_name), Some(ValueType::Resource { .. })) {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("delete target '{}' is not a resource variable in scope", target_name),
                    ));
                }
            }
            StmtKind::Query {
                var_name,
                res_name,
                filter_cols,
                filter_values,
            } => {
                if let Some(ridx) = ctx.resources.iter().position(|r| r.name == *res_name) {
                    check_query_filters(names, ctx, sc, "query", ridx, loc, filter_cols, filter_values, errors);
                    if let Some(v) = var_name {
                        sc.bind(
                            names,
                            ctx,
                            loc,
                            v,
                            ValueType::Resource {
                                name: res_name.clone(),
                                res_idx: Some(ridx),
                            },
                            errors,
                        );
                    }
                } else {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("unknown resource '{}' in query statement", res_name),
                    ));
                    if let Some(v) = var_name {
                        sc.bind(names, ctx, loc, v, ValueType::Unknown, errors);
                    }
                }
            }
            StmtKind::Assume { cond } => {
                let ct = check_expr(names, ctx, sc, cond, None, errors);
                if ct != ValueType::Unknown && ct != ValueType::Bool {
                    errors.push(fmt_err(
                        names,
                        cond.loc,
                        "`assume` condition must evaluate to bool".to_string(),
                    ));
                }
            }
            StmtKind::Return { value } => {
                let vt = check_expr(names, ctx, sc, value, None, errors);
                match expected_return {
                    Some(exp) => {
                        if vt != ValueType::Unknown && &vt != exp {
                            errors.push(fmt_err(
                                names,
                                loc,
                                "return expression does not match action return type".to_string(),
                            ));
                        }
                    }
                    None => errors.push(fmt_err(
                        names,
                        loc,
                        "`return` used in an action/event with no declared return type".to_string(),
                    )),
                }
            }
            StmtKind::ReturnQuery { res_name, filter_cols, filter_values } => {
                let Some(ridx) = ctx.resources.iter().position(|r| r.name == *res_name) else {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("unknown resource '{}' in return query", res_name),
                    ));
                    continue;
                };
                check_query_filters(names, ctx, sc, "return query", ridx, loc, filter_cols, filter_values, errors);
                match expected_return {
                    Some(ValueType::List { res_idx: Some(er), .. }) if *er == ridx => {}
                    None => errors.push(fmt_err(
                        names,
                        loc,
                        "`return query` used in an action with no declared list<...> return type".to_string(),
                    )),
                    Some(_) => errors.push(fmt_err(
                        names,
                        loc,
                        format!("`return query {}` does not match action return type", res_name),
                    )),
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let ct = check_expr(names, ctx, sc, cond, None, errors);
                if ct != ValueType::Unknown && ct != ValueType::Bool {
                    errors.push(fmt_err(
                        names,
                        cond.loc,
                        "`if` condition must evaluate to bool".to_string(),
                    ));
                }
                check_stmt_block(
                    names, ctx, actions, events, expected_return, sc, then_body,
                    out_calls, out_spawns, errors,
                );
                check_stmt_block(
                    names, ctx, actions, events, expected_return, sc, else_body,
                    out_calls, out_spawns, errors,
                );
            }
            StmtKind::Tx { locks, body, .. } => {
                for lvar in locks.iter() {
                    let is_res_var = matches!(sc.lookup(lvar), Some(ValueType::Resource { .. }));
                    let is_res_type = ctx.resources.iter().any(|r| &r.name == lvar);
                    if !is_res_var && !is_res_type {
                        errors.push(fmt_err(
                            names,
                            loc,
                            format!(
                                "tx lock target '{}' is neither a resource variable in scope nor a declared resource",
                                lvar
                            ),
                        ));
                    }
                }
                // `tx` is a transactional boundary, not a lexical scope curtain:
                // `let` bindings created inside `tx` remain visible in subsequent statements and later `tx` blocks.
                check_stmt_list(
                    names, ctx, actions, events, expected_return, sc, body,
                    out_calls, out_spawns, errors,
                );
            }
            StmtKind::ForQuery {
                var_name,
                res_name,
                filter_cols,
                filter_values,
                body,
            } => {
                if let Some(ridx) = ctx.resources.iter().position(|r| r.name == *res_name) {
                    check_query_filters(names, ctx, sc, "for-query", ridx, loc, filter_cols, filter_values, errors);
                    let saved = sc.items.len();
                    sc.bind(
                        names,
                        ctx,
                        loc,
                        var_name,
                        ValueType::Resource {
                            name: res_name.clone(),
                            res_idx: Some(ridx),
                        },
                        errors,
                    );
                    check_stmt_block(
                        names, ctx, actions, events, expected_return, sc, body,
                        out_calls, out_spawns, errors,
                    );
                    sc.truncate(saved);
                } else {
                    errors.push(fmt_err(
                        names,
                        loc,
                        format!("unknown resource '{}' in `for ... in query`", res_name),
                    ));
                }
            }
        }
    }
}

fn collect_fn_callees(stmts: &[Stmt], out: &mut Vec<String>) {
    for st in stmts {
        match &st.kind {
            StmtKind::FnCall { name, .. } => {
                if !out.contains(name) {
                    out.push(name.clone());
                }
            }
            StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => collect_fn_callees(body, out),
            StmtKind::If { then_body, else_body, .. } => {
                collect_fn_callees(then_body, out);
                collect_fn_callees(else_body, out);
            }
            StmtKind::Call { handlers, .. } | StmtKind::LetCall { handlers, .. } => {
                for h in handlers {
                    collect_fn_callees(&h.body, out);
                }
            }
            _ => {}
        }
    }
}

fn check_fn_cycles(names: &SourceNames, functions: &[FnDecl], errors: &mut Vec<String>) {
    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(functions.len());
    for f in functions {
        let mut callees = Vec::new();
        collect_fn_callees(&f.body, &mut callees);
        let edges = callees
            .iter()
            .filter_map(|c| functions.iter().position(|g| g.name == *c))
            .collect();
        adj.push(edges);
    }
    // 0 = unvisited, 1 = visiting, 2 = done
    let mut state = vec![0u8; functions.len()];
    fn dfs(
        u: usize,
        adj: &[Vec<usize>],
        state: &mut [u8],
        functions: &[FnDecl],
        names: &SourceNames,
        errors: &mut Vec<String>,
    ) {
        state[u] = 1;
        for &v in &adj[u] {
            if state[v] == 1 {
                errors.push(fmt_err(
                    names,
                    functions[u].loc,
                    format!(
                        "recursive helper function cycle involving '{}' and '{}'",
                        functions[u].name, functions[v].name
                    ),
                ));
            } else if state[v] == 0 {
                dfs(v, adj, state, functions, names, errors);
            }
        }
        state[u] = 2;
    }
    for i in 0..functions.len() {
        if state[i] == 0 {
            dfs(i, &adj, &mut state, functions, names, errors);
        }
    }
}

#[cfg(test)]
mod group_closure_tests {
    use super::*;

    /// `group g0`, `group g1 in g0`, ... `group g<n-1> in g<n-2>`, resolved and sema-checked.
    fn check_group_chain(n: usize) -> (Spec, Result<(), Vec<String>>) {
        let mut src = String::from("group g0\n");
        for i in 1..n {
            src.push_str(&format!("group g{} in g{}\n", i, i - 1));
        }
        src.push_str("resource A { states { X } }\n");
        let mut spec = Spec::default();
        crate::parser::parse_into_spec("g.bspec", &src, &mut spec).expect("parses");
        crate::layers::resolve_layers("g.bspec", &mut spec, None).expect("resolves");
        let result = sema_check("g.bspec", &mut spec);
        (spec, result)
    }

    #[test]
    fn long_group_chain_closes_transitively_and_quickly() {
        let started = std::time::Instant::now();
        let (spec, result) = check_group_chain(MAX_GROUPS);
        assert!(result.is_ok(), "{:?}", result);
        // The cubic closure took seconds here (20 s for 4,000 groups).
        assert!(started.elapsed() < std::time::Duration::from_secs(5), "took {:?}", started.elapsed());
        let last = MAX_GROUPS - 1;
        assert!(spec.group_closure[last][0], "the deepest group is inside the root");
        assert!(spec.group_closure[last][last]);
        assert!(!spec.group_closure[0][last], "the root is not inside its descendant");
    }

    #[test]
    fn too_many_groups_is_an_error() {
        let (_, result) = check_group_chain(MAX_GROUPS + 1);
        let errors = result.expect_err("over the cap");
        assert!(errors.iter().any(|e| e.contains("too many groups: 1025 declared, at most 1024")), "{:?}", errors);
    }
}
