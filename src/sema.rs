use crate::ast::*;

pub fn sema_check(filename: &str, spec: &mut Spec) -> Result<(), Vec<String>> {
    let mut errors = Vec::new();
    compute_group_closure(filename, spec, &mut errors);

    /* Resolve system group memberships */
    let group_names: Vec<String> = spec.groups.iter().map(|g| g.name.clone()).collect();
    for sys in &mut spec.systems {
        sys.group_idxs.clear();
        for gname in &sys.groups {
            match group_names.iter().position(|g| g == gname) {
                Some(gidx) => sys.group_idxs.push(gidx),
                None => errors.push(fmt_err(
                    filename,
                    sys.loc,
                    format!("system '{}' references unknown group '{}'", sys.name, gname),
                )),
            }
        }
    }

    /* Resolve resource initial states & field types */
    let res_names: Vec<String> = spec.resources.iter().map(|r| r.name.clone()).collect();
    for r in &mut spec.resources {
        if !r.states.is_empty() {
            if let Some(ref init_name) = r.initial_state {
                match r.states.iter().position(|s| s == init_name) {
                    Some(idx) => r.initial_state_idx = Some(idx),
                    None => errors.push(fmt_err(
                        filename,
                        r.loc,
                        format!("initial state '{}' not declared in resource '{}'", init_name, r.name),
                    )),
                }
            } else {
                r.initial_state_idx = Some(0);
            }
        }
        for f in &mut r.fields {
            resolve_type(filename, f.loc, &mut f.ty, &res_names, &mut errors);
        }
        for ix in &r.indexes {
            if ix.columns.is_empty() {
                errors.push(fmt_err(
                    filename,
                    ix.loc,
                    format!("index on resource '{}' must list at least one column", r.name),
                ));
            }
            for col in &ix.columns {
                let valid = col == "state" || r.fields.iter().any(|f| &f.name == col);
                if !valid {
                    errors.push(fmt_err(
                        filename,
                        ix.loc,
                        format!("index on resource '{}' references unknown column '{}'", r.name, col),
                    ));
                }
            }
        }
    }

    /* Resolve relation types */
    for rel in &mut spec.relations {
        resolve_type(filename, rel.loc, &mut rel.left_type, &res_names, &mut errors);
        resolve_type(filename, rel.loc, &mut rel.right_type, &res_names, &mut errors);
    }

    /* Resolve action & event parameter types + action return types + idempotency keys */
    for act in &mut spec.actions {
        for p in &mut act.params {
            resolve_type(filename, p.loc, &mut p.ty, &res_names, &mut errors);
        }
        if let Some(ref mut rt) = act.return_type {
            resolve_type(filename, act.loc, rt, &res_names, &mut errors);
        }
        if let Some(ref k) = act.idempotency_key {
            if !act.params.iter().any(|p| &p._name == k) {
                errors.push(fmt_err(
                    filename,
                    act.loc,
                    format!(
                        "idempotency key '{}' on action '{}' is not a declared parameter",
                        k, act.name
                    ),
                ));
            }
        }
    }
    for ev in &mut spec.events {
        for p in &mut ev.params {
            resolve_type(filename, p.loc, &mut p.ty, &res_names, &mut errors);
        }
        if let Some(ref k) = ev.idempotency_key {
            if !ev.params.iter().any(|p| &p._name == k) {
                errors.push(fmt_err(
                    filename,
                    ev.loc,
                    format!(
                        "idempotency key '{}' on event '{}' is not a declared parameter",
                        k, ev.name
                    ),
                ));
            }
        }
    }

    /* Build read-only lookup table for expression checking */
    let ctx = LookupCtx::from_spec(spec);

    /* Check rules */
    for rule in &mut spec.rules {
        let mut sc = Scope::new(false);
        let ty = check_expr(filename, &ctx, &mut sc, &mut rule.body, None, &mut errors);
        if ty != ValueType::Unknown && ty != ValueType::Bool {
            errors.push(fmt_err(
                filename,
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
            if let Some(sidx) = r.states.iter().position(|s| s == &lv.from_state) {
                lv.from_state_idx = Some(sidx);
            } else {
                errors.push(fmt_err(
                    filename,
                    lv.loc,
                    format!(
                        "liveness '{}': resource '{}' has no state '{}'",
                        lv.name, lv.res_name, lv.from_state
                    ),
                ));
            }
            for ts in &lv.target_states {
                if let Some(tidx) = r.states.iter().position(|s| s == ts) {
                    lv.target_state_idxs.push(tidx);
                } else {
                    errors.push(fmt_err(
                        filename,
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
                filename,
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
                filename,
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
                filename,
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
        let mut sc = Scope::new(false);
        sc.push(&perm.param_names[0], ValueType::Actor);
        for (i, ty) in expected_params.iter().enumerate() {
            sc.push(&perm.param_names[i + 1], ty.clone());
        }
        let ty = check_expr(filename, &ctx, &mut sc, &mut perm.body, None, &mut errors);
        if ty != ValueType::Unknown && ty != ValueType::Bool {
            errors.push(fmt_err(
                filename,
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
                    filename,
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
                if !act.required_faults.iter().any(|f| f == fname)
                    && !act.declared_faults.iter().any(|f| f == fname)
                {
                    errors.push(fmt_err(
                        filename,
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
                        filename,
                        br.loc,
                        format!(
                            "action '{}' spawns unknown event '{}' (not declared in this layer or an ancestor)",
                            act.name, sp
                        ),
                    ));
                }
            }
            if !br.body.is_empty() {
                let mut sc = Scope::new(false);
                sc.push("actor", ValueType::Actor);
                for p in &act.params {
                    sc.push(&p._name, p.ty.clone());
                }
                let mut extracted_calls = Vec::new();
                let mut extracted_spawns = Vec::new();
                check_stmt_block(
                    filename,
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

    /* Check events: resolve each `on <State>`, called actions, spawned events, and flow bodies */
    for ev in &mut spec.events {
        for callee in &ev.calls {
            if !action_full_sigs.iter().any(|(n, _, _)| n == callee) {
                errors.push(fmt_err(
                    filename,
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
                match ctx.resources[ridx].states.iter().position(|s| s == &h.state_name) {
                    Some(sidx) => h.state_idx = Some(sidx),
                    None => errors.push(fmt_err(
                        filename,
                        h.loc,
                        format!(
                            "event '{}' references unknown state '{}' on resource '{}'",
                            ev.name, h.state_name, ctx.resources[ridx].name
                        ),
                    )),
                }
            } else {
                errors.push(fmt_err(
                    filename,
                    h.loc,
                    format!("event '{}' has no resource parameter for state '{}'", ev.name, h.state_name),
                ));
            }
            for callee in &h.calls {
                if !action_full_sigs.iter().any(|(n, _, _)| n == callee) {
                    errors.push(fmt_err(
                        filename,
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
                        filename,
                        h.loc,
                        format!(
                            "event '{}' spawns unknown event '{}' (not declared in this layer or an ancestor)",
                            ev.name, sp
                        ),
                    ));
                }
            }
            if !h.body.is_empty() {
                let mut sc = Scope::new(false);
                for p in &ev.params {
                    sc.push(&p._name, p.ty.clone());
                }
                let mut extracted_calls = Vec::new();
                let mut extracted_spawns = Vec::new();
                check_stmt_block(
                    filename,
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

fn fmt_err(filename: &str, loc: SrcLoc, msg: String) -> String {
    format!("{}:{}:{}: semantic error: {}", filename, loc.line, loc.col, msg)
}

fn resolve_type(
    filename: &str,
    loc: SrcLoc,
    ty: &mut ValueType,
    res_names: &[String],
    errors: &mut Vec<String>,
) {
    if let ValueType::Resource { name, res_idx } = ty {
        match res_names.iter().position(|n| n == name) {
            Some(idx) => *res_idx = Some(idx),
            None => {
                errors.push(fmt_err(
                    filename,
                    loc,
                    format!("unknown resource type '{}'", name),
                ));
                *ty = ValueType::Unknown;
            }
        }
    }
}

fn compute_group_closure(filename: &str, spec: &mut Spec, errors: &mut Vec<String>) {
    let n = spec.groups.len();
    let mut closure = vec![vec![false; n]; n];
    for i in 0..n {
        closure[i][i] = true;
        for parent in &spec.groups[i].parents {
            match spec.groups.iter().position(|g| &g.name == parent) {
                Some(pidx) => closure[i][pidx] = true,
                None => errors.push(fmt_err(
                    filename,
                    spec.groups[i].loc,
                    format!("unknown parent group '{}'", parent),
                )),
            }
        }
    }
    for k in 0..n {
        for i in 0..n {
            if !closure[i][k] {
                continue;
            }
            for j in 0..n {
                if closure[k][j] {
                    closure[i][j] = true;
                }
            }
        }
    }
    for i in 0..n {
        for j in (i + 1)..n {
            if closure[i][j] && closure[j][i] {
                errors.push(fmt_err(
                    filename,
                    spec.groups[i].loc,
                    format!(
                        "group hierarchy cycle detected between '{}' and '{}'",
                        spec.groups[i].name, spec.groups[j].name
                    ),
                ));
            }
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
        }
    }
}

struct Scope {
    items: Vec<(String, ValueType)>,
    allow_permitted: bool,
}

impl Scope {
    fn new(allow_permitted: bool) -> Self {
        Self {
            items: Vec::new(),
            allow_permitted,
        }
    }

    fn push(&mut self, name: &str, ty: ValueType) {
        self.items.push((name.to_string(), ty));
    }

    fn lookup(&self, name: &str) -> Option<&ValueType> {
        self.items
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, t)| t)
    }
}

fn check_expr(
    filename: &str,
    ctx: &LookupCtx,
    sc: &mut Scope,
    expr: &mut Expr,
    expected_state_res: Option<usize>,
    errors: &mut Vec<String>,
) -> ValueType {
    let loc = expr.loc;
    let ty = match &mut expr.kind {
        ExprKind::IntLit(_) => ValueType::Int,
        ExprKind::BoolLit(_) => ValueType::Bool,
        ExprKind::Ident {
            name,
            state_res_idx,
            state_val_idx,
            system_idx,
        } => {
            if name == "permitted" {
                if !sc.allow_permitted {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        "'permitted' can only be used inside action guards".to_string(),
                    ));
                    ValueType::Unknown
                } else {
                    ValueType::Bool
                }
            } else if let Some(t) = sc.lookup(name) {
                t.clone()
            } else if let Some(sidx) = ctx.systems.iter().position(|s| s == name) {
                *system_idx = Some(sidx);
                ValueType::Actor
            } else if let Some(ridx) = expected_state_res {
                if let Some(sidx) = ctx.resources[ridx].states.iter().position(|s| s == name) {
                    *state_res_idx = Some(ridx);
                    *state_val_idx = Some(sidx);
                    ValueType::State { res_idx: ridx }
                } else {
                    errors.push(fmt_err(filename, loc, format!("undefined identifier '{}'", name)));
                    ValueType::Unknown
                }
            } else {
                let mut found = Vec::new();
                for (ridx, r) in ctx.resources.iter().enumerate() {
                    if let Some(sidx) = r.states.iter().position(|s| s == name) {
                        found.push((ridx, sidx));
                    }
                }
                if found.len() == 1 {
                    let (ridx, sidx) = found[0];
                    *state_res_idx = Some(ridx);
                    *state_val_idx = Some(sidx);
                    ValueType::State { res_idx: ridx }
                } else if found.len() > 1 {
                    errors.push(fmt_err(filename, loc, format!("ambiguous state literal '{}'", name)));
                    ValueType::Unknown
                } else {
                    errors.push(fmt_err(filename, loc, format!("undefined identifier '{}'", name)));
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
            let tgt_ty = check_expr(filename, ctx, sc, target, None, errors);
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
                                filename,
                                loc,
                                format!("resource '{}' has no states", r.name),
                            ));
                            ValueType::Unknown
                        } else {
                            *field_idx = None;
                            ValueType::State { res_idx: ridx }
                        }
                    } else if let Some(fidx) = r.fields.iter().position(|(n, _)| n == field) {
                        *field_idx = Some(fidx);
                        r.fields[fidx].1.clone()
                    } else {
                        errors.push(fmt_err(
                            filename,
                            loc,
                            format!("resource '{}' has no field '{}'", r.name, field),
                        ));
                        ValueType::Unknown
                    }
                }
                ValueType::Unknown => ValueType::Unknown,
                _ => {
                    errors.push(fmt_err(
                        filename,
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
                let t0 = check_expr(filename, ctx, sc, arg0, None, errors);
                let t1 = check_expr(filename, ctx, sc, arg1, None, errors);
                if t0 != ValueType::Unknown && t0 != ctx.relations[ridx].left {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        format!("first argument to relation '{}' has wrong type", name),
                    ));
                }
                if t1 != ValueType::Unknown && t1 != ctx.relations[ridx].right {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        format!("second argument to relation '{}' has wrong type", name),
                    ));
                }
                ValueType::Bool
            } else {
                errors.push(fmt_err(filename, loc, format!("unknown relation '{}'", name)));
                ValueType::Unknown
            }
        }
        ExprKind::InGroup {
            actor,
            group_name,
            group_idx,
        } => {
            let at = check_expr(filename, ctx, sc, actor, None, errors);
            if at != ValueType::Unknown && at != ValueType::Actor {
                errors.push(fmt_err(
                    filename,
                    loc,
                    "left side of 'in' must be an Actor".to_string(),
                ));
            }
            match ctx.groups.iter().position(|g| g == group_name) {
                Some(gidx) => *group_idx = Some(gidx),
                None => errors.push(fmt_err(
                    filename,
                    loc,
                    format!("unknown group '{}'", group_name),
                )),
            }
            ValueType::Bool
        }
        ExprKind::Unary { op, operand } => {
            let t = check_expr(filename, ctx, sc, operand, None, errors);
            match op {
                UnaryOp::Not => {
                    if t != ValueType::Unknown && t != ValueType::Bool {
                        errors.push(fmt_err(filename, loc, "'!' requires a bool operand".to_string()));
                    }
                    ValueType::Bool
                }
                UnaryOp::Neg => {
                    if t != ValueType::Unknown && t != ValueType::Int {
                        errors.push(fmt_err(filename, loc, "unary '-' requires an int operand".to_string()));
                    }
                    ValueType::Int
                }
            }
        }
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::Eq | BinaryOp::Neq => {
                let lt = check_expr(filename, ctx, sc, lhs, None, errors);
                let hint = match lt {
                    ValueType::State { res_idx } => Some(res_idx),
                    _ => None,
                };
                let rt = check_expr(filename, ctx, sc, rhs, hint, errors);
                if lt != ValueType::Unknown && rt != ValueType::Unknown && lt != rt {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        "incompatible types in equality comparison".to_string(),
                    ));
                }
                ValueType::Bool
            }
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                let lt = check_expr(filename, ctx, sc, lhs, None, errors);
                let rt = check_expr(filename, ctx, sc, rhs, None, errors);
                if (lt != ValueType::Unknown && lt != ValueType::Int)
                    || (rt != ValueType::Unknown && rt != ValueType::Int)
                {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        "arithmetic operator requires int operands".to_string(),
                    ));
                }
                ValueType::Int
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let lt = check_expr(filename, ctx, sc, lhs, None, errors);
                let rt = check_expr(filename, ctx, sc, rhs, None, errors);
                if (lt != ValueType::Unknown && lt != ValueType::Int)
                    || (rt != ValueType::Unknown && rt != ValueType::Int)
                {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        "comparison operator requires int operands".to_string(),
                    ));
                }
                ValueType::Bool
            }
            BinaryOp::And | BinaryOp::Or | BinaryOp::Implies => {
                let lt = check_expr(filename, ctx, sc, lhs, None, errors);
                let rt = check_expr(filename, ctx, sc, rhs, None, errors);
                if (lt != ValueType::Unknown && lt != ValueType::Bool)
                    || (rt != ValueType::Unknown && rt != ValueType::Bool)
                {
                    errors.push(fmt_err(
                        filename,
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
            if let Some(ridx) = ctx.resources.iter().position(|r| &r.name == res_name) {
                *res_idx = Some(ridx);
                let saved = sc.items.len();
                sc.push(
                    var_name,
                    ValueType::Resource {
                        name: res_name.clone(),
                        res_idx: Some(ridx),
                    },
                );
                let bt = check_expr(filename, ctx, sc, body, None, errors);
                sc.items.truncate(saved);
                if bt != ValueType::Unknown && bt != ValueType::Bool {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        "quantifier body must be a bool expression".to_string(),
                    ));
                }
                ValueType::Bool
            } else {
                errors.push(fmt_err(
                    filename,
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

#[allow(clippy::too_many_arguments)]
fn check_stmt_block(
    filename: &str,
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
        filename, ctx, actions, events, expected_return, sc, stmts,
        out_calls, out_spawns, errors,
    );
    sc.items.truncate(saved);
}

#[allow(clippy::too_many_arguments)]
fn check_stmt_list(
    filename: &str,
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
                ..
            } => {
                out_calls.push(callee.clone());
                if let Some((_, param_tys, ret_ty)) = actions.iter().find(|(n, _, _)| n == callee) {
                    if !args.is_empty() && args.len() != param_tys.len() {
                        errors.push(fmt_err(
                            filename,
                            loc,
                            format!("call '{}' expects {} arg(s), got {}", callee, param_tys.len(), args.len()),
                        ));
                    }
                    for (i, arg) in args.iter_mut().enumerate() {
                        let at = check_expr(filename, ctx, sc, arg, None, errors);
                        if let Some(pt) = param_tys.get(i) {
                            if at != ValueType::Unknown && &at != pt {
                                errors.push(fmt_err(
                                    filename,
                                    arg.loc,
                                    format!("argument {} to '{}' has wrong type", i + 1, callee),
                                ));
                            }
                        }
                    }
                    match ret_ty {
                        Some(rt) => sc.push(var_name, rt.clone()),
                        None => {
                            errors.push(fmt_err(
                                filename,
                                loc,
                                format!("cannot bind response of '{}' because it has no return type (`-> Type`)", callee),
                            ));
                            sc.push(var_name, ValueType::Unknown);
                        }
                    }
                } else {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        format!("unknown action '{}' in call", callee),
                    ));
                    sc.push(var_name, ValueType::Unknown);
                }
            }
            StmtKind::Call { callee, args, .. } => {
                out_calls.push(callee.clone());
                if let Some((_, param_tys, _)) = actions.iter().find(|(n, _, _)| n == callee) {
                    if !args.is_empty() && args.len() != param_tys.len() {
                        errors.push(fmt_err(
                            filename,
                            loc,
                            format!("call '{}' expects {} arg(s), got {}", callee, param_tys.len(), args.len()),
                        ));
                    }
                    for (i, arg) in args.iter_mut().enumerate() {
                        let at = check_expr(filename, ctx, sc, arg, None, errors);
                        if let Some(pt) = param_tys.get(i) {
                            if at != ValueType::Unknown && &at != pt {
                                errors.push(fmt_err(
                                    filename,
                                    arg.loc,
                                    format!("argument {} to '{}' has wrong type", i + 1, callee),
                                ));
                            }
                        }
                    }
                } else {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        format!("unknown action '{}' in call", callee),
                    ));
                }
            }
            StmtKind::Spawn { event_name, args } => {
                out_spawns.push(event_name.clone());
                if let Some((_, param_tys)) = events.iter().find(|(n, _)| n == event_name) {
                    if !args.is_empty() && args.len() != param_tys.len() {
                        errors.push(fmt_err(
                            filename,
                            loc,
                            format!("spawn '{}' expects {} arg(s), got {}", event_name, param_tys.len(), args.len()),
                        ));
                    }
                    for (i, arg) in args.iter_mut().enumerate() {
                        let at = check_expr(filename, ctx, sc, arg, None, errors);
                        if let Some(pt) = param_tys.get(i) {
                            if at != ValueType::Unknown && &at != pt {
                                errors.push(fmt_err(
                                    filename,
                                    arg.loc,
                                    format!("argument {} to spawn '{}' has wrong type", i + 1, event_name),
                                ));
                            }
                        }
                    }
                } else {
                    errors.push(fmt_err(
                        filename,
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
                        filename,
                        loc,
                        format!("assignment target '{}' is not a resource variable", target_name),
                    ));
                    continue;
                };
                let r = &ctx.resources[ridx];
                if field_name == "state" {
                    let vt = check_expr(filename, ctx, sc, value, Some(ridx), errors);
                    if vt != ValueType::Unknown && vt != (ValueType::State { res_idx: ridx }) {
                        errors.push(fmt_err(
                            filename,
                            loc,
                            format!("invalid state assigned to '{}.state'", target_name),
                        ));
                    }
                } else if let Some(fidx) = r.fields.iter().position(|(n, _)| n == field_name) {
                    let vt = check_expr(filename, ctx, sc, value, None, errors);
                    if vt != ValueType::Unknown && vt != r.fields[fidx].1 {
                        errors.push(fmt_err(
                            filename,
                            loc,
                            format!("type mismatch assigning to '{}.{}'", target_name, field_name),
                        ));
                    }
                } else {
                    errors.push(fmt_err(
                        filename,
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
                if let Some(ridx) = ctx.resources.iter().position(|r| r.name == *res_name) {
                    let r = &ctx.resources[ridx];
                    for (fname, val) in fields.iter_mut() {
                        if fname == "state" {
                            let vt = check_expr(filename, ctx, sc, val, Some(ridx), errors);
                            if vt != ValueType::Unknown && vt != (ValueType::State { res_idx: ridx }) {
                                errors.push(fmt_err(
                                    filename,
                                    val.loc,
                                    format!("invalid state in create '{}' initializer", res_name),
                                ));
                            }
                        } else if let Some(fidx) = r.fields.iter().position(|(n, _)| n == fname) {
                            let vt = check_expr(filename, ctx, sc, val, None, errors);
                            if vt != ValueType::Unknown && vt != r.fields[fidx].1 {
                                errors.push(fmt_err(
                                    filename,
                                    val.loc,
                                    format!("type mismatch for field '{}' in create '{}'", fname, res_name),
                                ));
                            }
                        } else {
                            errors.push(fmt_err(
                                filename,
                                val.loc,
                                format!("resource '{}' has no field '{}'", res_name, fname),
                            ));
                        }
                    }
                    if let Some(v) = var_name {
                        sc.push(
                            v,
                            ValueType::Resource {
                                name: res_name.clone(),
                                res_idx: Some(ridx),
                            },
                        );
                    }
                } else {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        format!("unknown resource '{}' in create statement", res_name),
                    ));
                    if let Some(v) = var_name {
                        sc.push(v, ValueType::Unknown);
                    }
                }
            }
            StmtKind::Delete { target_name, by_key } => {
                if let Some(ref mut kexpr) = by_key {
                    if !ctx.resources.iter().any(|r| r.name == *target_name) {
                        errors.push(fmt_err(
                            filename,
                            loc,
                            format!("unknown resource '{}' in `delete ... by(...)`", target_name),
                        ));
                    }
                    check_expr(filename, ctx, sc, kexpr, None, errors);
                } else if !matches!(sc.lookup(target_name), Some(ValueType::Resource { .. })) {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        format!("delete target '{}' is not a resource variable in scope", target_name),
                    ));
                }
            }
            StmtKind::Query {
                var_name,
                res_name,
                filter_cols,
            } => {
                if let Some(ridx) = ctx.resources.iter().position(|r| r.name == *res_name) {
                    let r = &ctx.resources[ridx];
                    for col in filter_cols.iter() {
                        let valid = col == "state" || r.fields.iter().any(|(n, _)| n == col);
                        if !valid {
                            errors.push(fmt_err(
                                filename,
                                loc,
                                format!("query on '{}' filters by unknown column '{}'", res_name, col),
                            ));
                        }
                    }
                    if let Some(v) = var_name {
                        sc.push(
                            v,
                            ValueType::Resource {
                                name: res_name.clone(),
                                res_idx: Some(ridx),
                            },
                        );
                    }
                } else {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        format!("unknown resource '{}' in query statement", res_name),
                    ));
                    if let Some(v) = var_name {
                        sc.push(v, ValueType::Unknown);
                    }
                }
            }
            StmtKind::Assume { cond } => {
                let ct = check_expr(filename, ctx, sc, cond, None, errors);
                if ct != ValueType::Unknown && ct != ValueType::Bool {
                    errors.push(fmt_err(
                        filename,
                        cond.loc,
                        "`assume` condition must evaluate to bool".to_string(),
                    ));
                }
            }
            StmtKind::Return { value } => {
                let vt = check_expr(filename, ctx, sc, value, None, errors);
                match expected_return {
                    Some(exp) => {
                        if vt != ValueType::Unknown && &vt != exp {
                            errors.push(fmt_err(
                                filename,
                                loc,
                                "return expression does not match action return type".to_string(),
                            ));
                        }
                    }
                    None => errors.push(fmt_err(
                        filename,
                        loc,
                        "`return` used in an action/event with no declared return type".to_string(),
                    )),
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let ct = check_expr(filename, ctx, sc, cond, None, errors);
                if ct != ValueType::Unknown && ct != ValueType::Bool {
                    errors.push(fmt_err(
                        filename,
                        cond.loc,
                        "`if` condition must evaluate to bool".to_string(),
                    ));
                }
                check_stmt_block(
                    filename, ctx, actions, events, expected_return, sc, then_body,
                    out_calls, out_spawns, errors,
                );
                check_stmt_block(
                    filename, ctx, actions, events, expected_return, sc, else_body,
                    out_calls, out_spawns, errors,
                );
            }
            StmtKind::Tx { locks, body, .. } => {
                for lvar in locks.iter() {
                    let is_res_var = matches!(sc.lookup(lvar), Some(ValueType::Resource { .. }));
                    let is_res_type = ctx.resources.iter().any(|r| &r.name == lvar);
                    if !is_res_var && !is_res_type {
                        errors.push(fmt_err(
                            filename,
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
                    filename, ctx, actions, events, expected_return, sc, body,
                    out_calls, out_spawns, errors,
                );
            }
            StmtKind::ForQuery {
                var_name,
                res_name,
                filter_cols,
                body,
            } => {
                if let Some(ridx) = ctx.resources.iter().position(|r| r.name == *res_name) {
                    let r = &ctx.resources[ridx];
                    for col in filter_cols.iter() {
                        let valid = col == "state" || r.fields.iter().any(|(n, _)| n == col);
                        if !valid {
                            errors.push(fmt_err(
                                filename,
                                loc,
                                format!("for-query on '{}' filters by unknown column '{}'", res_name, col),
                            ));
                        }
                    }
                    let saved = sc.items.len();
                    sc.push(
                        var_name,
                        ValueType::Resource {
                            name: res_name.clone(),
                            res_idx: Some(ridx),
                        },
                    );
                    check_stmt_block(
                        filename, ctx, actions, events, expected_return, sc, body,
                        out_calls, out_spawns, errors,
                    );
                    sc.items.truncate(saved);
                } else {
                    errors.push(fmt_err(
                        filename,
                        loc,
                        format!("unknown resource '{}' in `for ... in query`", res_name),
                    ));
                }
            }
        }
    }
}
