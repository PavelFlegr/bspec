use crate::ast::*;

use super::naming::*;

#[derive(Debug, Clone)]
pub struct BoundVar {
    pub bspec_name: String,
    pub zig_ident: String,
    pub ty: ValueType,
    pub is_ptr: bool,
}

pub struct ExprCtx<'a> {
    pub vars: &'a [BoundVar],
    pub tx_conn_expr: &'a str,
    pub caller_actor_expr: &'a str,
    pub jwt_groups_expr: &'a str,
    pub ov_var: Option<&'a str>,
}

/// Returns all state indices in `res` that match `target_idx` (itself plus any transitive children via `state_parent_map`).
pub fn matching_state_indices(res: &ResourceDecl, target_idx: usize) -> Vec<usize> {
    let mut out = vec![target_idx];
    for s in 0..res.states.len() {
        if s == target_idx {
            continue;
        }
        let mut cur = s;
        let mut steps = 0;
        while let Some(p) = res.state_parent_map.get(cur).copied().flatten() {
            if p == target_idx {
                out.push(s);
                break;
            }
            cur = p;
            steps += 1;
            if steps > res.states.len() {
                break;
            }
        }
    }
    out
}

/// Returns true if evaluating `e` can perform integer arithmetic or narrowing that needs an overflow flag `ov: *bool`.
pub fn expr_needs_overflow_flag(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Unary { op: UnaryOp::Neg, .. } => true,
        ExprKind::Unary { op: UnaryOp::Not, operand } => expr_needs_overflow_flag(operand),
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => true,
            _ => expr_needs_overflow_flag(lhs) || expr_needs_overflow_flag(rhs),
        },
        ExprKind::InGroup { actor, .. } => expr_needs_overflow_flag(actor),
        ExprKind::RelCall { arg0, arg1, .. } => {
            expr_needs_overflow_flag(arg0) || expr_needs_overflow_flag(arg1)
        }
        // Quantifiers run in PostgreSQL using arbitrary-precision NUMERIC, though outer bound expressions may not need ov unless arithmetic
        ExprKind::Quant { body, .. } => expr_needs_overflow_flag(body),
        _ => false,
    }
}

pub fn infer_expr_type(e: &Expr, vars: &[BoundVar], spec: &Spec) -> ValueType {
    if e.ty != ValueType::Unknown {
        return e.ty.clone();
    }
    match &e.kind {
        ExprKind::IntLit(_) => ValueType::Int,
        ExprKind::BoolLit(_) => ValueType::Bool,
        ExprKind::Ident {
            name,
            state_res_idx,
            system_idx,
            ..
        } => {
            if let Some(ri) = state_res_idx {
                return ValueType::State { res_idx: *ri };
            }
            if system_idx.is_some() {
                return ValueType::Actor;
            }
            if let Some(bv) = vars.iter().rev().find(|v| v.bspec_name == *name) {
                return bv.ty.clone();
            }
            ValueType::Unknown
        }
        ExprKind::Field {
            target,
            field,
            res_idx,
            ..
        } => {
            if field == "id" {
                return ValueType::Key;
            }
            if field == "version" {
                return ValueType::Int;
            }
            let r_opt = res_idx
                .and_then(|ri| spec.resources.get(ri))
                .or_else(|| match infer_expr_type(target, vars, spec) {
                    ValueType::Resource { name, .. } => spec.resources.iter().find(|r| r.name == name),
                    _ => None,
                });
            if let Some(r) = r_opt {
                if field == "state" && !r.states.is_empty() {
                    if let Some(ri) = spec.resources.iter().position(|x| x.name == r.name) {
                        return ValueType::State { res_idx: ri };
                    }
                }
                if let Some(f) = r.fields.iter().find(|f| f.name == *field) {
                    return f.ty.clone();
                }
            }
            ValueType::Unknown
        }
        ExprKind::Unary { op: UnaryOp::Neg, .. } => ValueType::Int,
        ExprKind::Unary { op: UnaryOp::Not, .. }
        | ExprKind::InGroup { .. }
        | ExprKind::RelCall { .. }
        | ExprKind::Quant { .. } => ValueType::Bool,
        ExprKind::Binary { op, .. } => match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => ValueType::Int,
            _ => ValueType::Bool,
        },
    }
}

fn is_state_lit(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Ident { state_val_idx: Some(_), .. })
}

/* ==================== 1. Pure In-Memory Rule Emitter (`validate()`) ==================== */

fn infer_rule_expr_type(e: &Expr, var_name: &str, r: &ResourceDecl, ridx: usize, spec: &Spec) -> ValueType {
    let _ = spec;
    if e.ty != ValueType::Unknown {
        return e.ty.clone();
    }
    match &e.kind {
        ExprKind::IntLit(_) => ValueType::Int,
        ExprKind::BoolLit(_) => ValueType::Bool,
        ExprKind::Ident {
            name,
            state_res_idx,
            system_idx,
            ..
        } => {
            if let Some(ri) = state_res_idx {
                ValueType::State { res_idx: *ri }
            } else if system_idx.is_some() {
                ValueType::Actor
            } else if name == var_name {
                ValueType::Resource {
                    name: r.name.clone(),
                    res_idx: Some(ridx),
                }
            } else {
                ValueType::Unknown
            }
        }
        ExprKind::Field { target, field, .. } => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if name == var_name {
                    if field == "id" {
                        return ValueType::Key;
                    }
                    if field == "version" {
                        return ValueType::Int;
                    }
                    if field == "state" && !r.states.is_empty() {
                        return ValueType::State { res_idx: ridx };
                    }
                    if let Some(f) = r.fields.iter().find(|f| f.name == *field) {
                        return f.ty.clone();
                    }
                }
            }
            ValueType::Unknown
        }
        ExprKind::Unary { op: UnaryOp::Neg, .. } => ValueType::Int,
        _ => ValueType::Bool,
    }
}

fn emit_rule_int128(e: &Expr, var_name: &str, r: &ResourceDecl, ov_var: &str, spec: &Spec) -> Option<String> {
    match &e.kind {
        ExprKind::IntLit(n) => Some(format!("@as(i128, {})", n)),
        ExprKind::Field { target, field, .. } => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if name == var_name {
                    if field == "version" {
                        return Some("@as(i128, self.version)".to_string());
                    }
                    if r.fields.iter().any(|f| f.name == *field && f.ty == ValueType::Int) {
                        return Some(format!("@as(i128, self.{})", zig_struct_field(field)));
                    }
                }
            }
            None
        }
        ExprKind::Unary { op: UnaryOp::Neg, operand } => {
            let inner = emit_rule_int128(operand, var_name, r, ov_var, spec)?;
            Some(format!("checkedNeg({}, &{})", inner, ov_var))
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = emit_rule_int128(lhs, var_name, r, ov_var, spec)?;
            let rs = emit_rule_int128(rhs, var_name, r, ov_var, spec)?;
            match op {
                BinaryOp::Add => Some(format!("checkedAdd({}, {}, &{})", l, rs, ov_var)),
                BinaryOp::Sub => Some(format!("checkedSub({}, {}, &{})", l, rs, ov_var)),
                BinaryOp::Mul => Some(format!("checkedMul({}, {}, &{})", l, rs, ov_var)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn emit_rule_state(e: &Expr, var_name: &str, r: &ResourceDecl, spec: &Spec) -> Option<String> {
    match &e.kind {
        ExprKind::Ident {
            state_res_idx: Some(ri),
            state_val_idx: Some(si),
            ..
        } => {
            let rr = &spec.resources[*ri];
            Some(format!(
                "{}State.{}",
                res_type_ident(spec, &rr.name),
                zig_enum_member(&rr.states[*si])
            ))
        }
        ExprKind::Field { target, field, .. } => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if name == var_name && field == "state" && !r.states.is_empty() {
                    return Some("self.state".to_string());
                }
            }
            None
        }
        _ => None,
    }
}

fn emit_rule_str_id(e: &Expr, var_name: &str, r: &ResourceDecl, spec: &Spec) -> Option<String> {
    match &e.kind {
        ExprKind::Ident { name, system_idx, .. } => {
            if let Some(si) = system_idx {
                return Some(format!("SYSTEM_{}", to_screaming(&spec.systems[*si].name)));
            }
            if name == var_name {
                return Some("self.id".to_string());
            }
            None
        }
        ExprKind::Field { target, field, .. } => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if name == var_name {
                    if field == "id" {
                        return Some("self.id".to_string());
                    }
                    if let Some(f) = r.fields.iter().find(|f| f.name == *field) {
                        if matches!(
                            f.ty,
                            ValueType::Key | ValueType::Actor | ValueType::Resource { .. }
                        ) {
                            return Some(format!("self.{}", zig_struct_field(field)));
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}

pub fn emit_rule_expr(
    e: &Expr,
    var_name: &str,
    r: &ResourceDecl,
    ridx: usize,
    ov_var: &str,
    spec: &Spec,
) -> Option<String> {
    match &e.kind {
        ExprKind::BoolLit(b) => Some(if *b { "true" } else { "false" }.to_string()),
        ExprKind::Field { target, field, .. } => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if name == var_name
                    && r.fields
                        .iter()
                        .any(|f| f.name == *field && f.ty == ValueType::Bool)
                {
                    return Some(format!("self.{}", zig_struct_field(field)));
                }
            }
            None
        }
        ExprKind::Unary { op: UnaryOp::Not, operand } => {
            let inner = emit_rule_expr(operand, var_name, r, ridx, ov_var, spec)?;
            Some(format!("!({})", inner))
        }
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And => {
                let l = emit_rule_expr(lhs, var_name, r, ridx, ov_var, spec)?;
                let rs = emit_rule_expr(rhs, var_name, r, ridx, ov_var, spec)?;
                Some(format!("(({}) and ({}))", l, rs))
            }
            BinaryOp::Or => {
                let l = emit_rule_expr(lhs, var_name, r, ridx, ov_var, spec)?;
                let rs = emit_rule_expr(rhs, var_name, r, ridx, ov_var, spec)?;
                Some(format!("(({}) or ({}))", l, rs))
            }
            BinaryOp::Implies => {
                let l = emit_rule_expr(lhs, var_name, r, ridx, ov_var, spec)?;
                let rs = emit_rule_expr(rhs, var_name, r, ridx, ov_var, spec)?;
                Some(format!("(!({}) or ({}))", l, rs))
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let l = emit_rule_int128(lhs, var_name, r, ov_var, spec)?;
                let rs = emit_rule_int128(rhs, var_name, r, ov_var, spec)?;
                let sym = match op {
                    BinaryOp::Lt => "<",
                    BinaryOp::Le => "<=",
                    BinaryOp::Gt => ">",
                    BinaryOp::Ge => ">=",
                    _ => unreachable!(),
                };
                Some(format!("({} {} {})", l, sym, rs))
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                let lty = infer_rule_expr_type(lhs, var_name, r, ridx, spec);
                let rty = infer_rule_expr_type(rhs, var_name, r, ridx, spec);
                let ty = if lty != ValueType::Unknown { lty } else { rty };
                let is_eq = *op == BinaryOp::Eq;
                match ty {
                    ValueType::Int => {
                        let l = emit_rule_int128(lhs, var_name, r, ov_var, spec)?;
                        let rs = emit_rule_int128(rhs, var_name, r, ov_var, spec)?;
                        Some(if is_eq {
                            format!("({} == {})", l, rs)
                        } else {
                            format!("({} != {})", l, rs)
                        })
                    }
                    ValueType::Bool => {
                        let l = emit_rule_expr(lhs, var_name, r, ridx, ov_var, spec)?;
                        let rs = emit_rule_expr(rhs, var_name, r, ridx, ov_var, spec)?;
                        Some(if is_eq {
                            format!("({} == {})", l, rs)
                        } else {
                            format!("({} != {})", l, rs)
                        })
                    }
                    ValueType::State { .. } => {
                        let l = emit_rule_state(lhs, var_name, r, spec)?;
                        let rs = emit_rule_state(rhs, var_name, r, spec)?;
                        if is_state_lit(rhs) && !is_state_lit(lhs) {
                            Some(if is_eq {
                                format!("{}.matches({})", l, rs)
                            } else {
                                format!("!{}.matches({})", l, rs)
                            })
                        } else if is_state_lit(lhs) && !is_state_lit(rhs) {
                            Some(if is_eq {
                                format!("{}.matches({})", rs, l)
                            } else {
                                format!("!{}.matches({})", rs, l)
                            })
                        } else {
                            Some(if is_eq {
                                format!("({} == {})", l, rs)
                            } else {
                                format!("({} != {})", l, rs)
                            })
                        }
                    }
                    ValueType::Key | ValueType::Actor | ValueType::Resource { .. } => {
                        let l = emit_rule_str_id(lhs, var_name, r, spec)?;
                        let rs = emit_rule_str_id(rhs, var_name, r, spec)?;
                        Some(if is_eq {
                            format!("std.mem.eql(u8, {}, {})", l, rs)
                        } else {
                            format!("!std.mem.eql(u8, {}, {})", l, rs)
                        })
                    }
                    ValueType::Unknown => None,
                }
            }
            _ => None,
        },
        // Quant, RelCall, InGroup require DB / Runtime context and are evaluated via `validateDbRules`
        _ => None,
    }
}

/* ==================== 2. Runtime Expression Emitter (Permissions & Action/Event Bodies) ==================== */

fn emit_res_struct_expr(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    match &e.kind {
        ExprKind::Ident { name, .. } => {
            if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                return bv.zig_ident.clone();
            }
            zig_struct_field(name)
        }
        ExprKind::Field { target, field, .. } => {
            format!("{}.{}", emit_res_struct_expr(target, ctx, spec), zig_struct_field(field))
        }
        _ => emit_str_id_expr(e, ctx, spec),
    }
}

pub fn emit_str_id_expr(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    match &e.kind {
        ExprKind::Ident {
            name,
            system_idx,
            state_res_idx,
            state_val_idx,
        } => {
            if let Some(si) = system_idx {
                return format!("SYSTEM_{}", to_screaming(&spec.systems[*si].name));
            }
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                return zig_str_lit(&spec.resources[*ri].states[*si]);
            }
            if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                return match bv.ty {
                    ValueType::Resource { .. } => format!("{}.id", bv.zig_ident),
                    ValueType::State { .. } => format!("{}.asStr()", bv.zig_ident),
                    ValueType::Int => format!("fmtInt(arena, {})", bv.zig_ident),
                    ValueType::Bool => format!("fmtBool({})", bv.zig_ident),
                    _ => bv.zig_ident.clone(),
                };
            }
            zig_struct_field(name)
        }
        ExprKind::Field { target, field, .. } => {
            let base = emit_res_struct_expr(target, ctx, spec);
            if field == "id" {
                return format!("{}.id", base);
            }
            if field == "state" {
                return format!("{}.state.asStr()", base);
            }
            let fty = infer_expr_type(e, ctx.vars, spec);
            match fty {
                ValueType::Int => format!("fmtInt(arena, {}.{})", base, zig_struct_field(field)),
                ValueType::Bool => format!("fmtBool({}.{})", base, zig_struct_field(field)),
                ValueType::State { .. } => format!("{}.{}.asStr()", base, zig_struct_field(field)),
                // Key, Actor, AND Resource foreign-key (`ref`) fields on structs are all `[]const u8`!
                _ => format!("{}.{}", base, zig_struct_field(field)),
            }
        }
        _ => match infer_expr_type(e, ctx.vars, spec) {
            ValueType::Int => format!("fmtInt(arena, {})", emit_i64_expr(e, ctx, spec)),
            ValueType::Bool => format!("fmtBool({})", emit_bool_expr(e, ctx, spec)),
            ValueType::State { .. } => format!("({}).asStr()", emit_state_expr(e, ctx, spec)),
            _ => "\"\"".to_string(),
        },
    }
}

pub fn emit_state_expr(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    match &e.kind {
        ExprKind::Ident {
            name,
            state_res_idx,
            state_val_idx,
            ..
        } => {
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                let rr = &spec.resources[*ri];
                return format!(
                    "{}State.{}",
                    res_type_ident(spec, &rr.name),
                    zig_enum_member(&rr.states[*si])
                );
            }
            if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                return bv.zig_ident.clone();
            }
            zig_struct_field(name)
        }
        ExprKind::Field { target, field, .. } => {
            format!("{}.{}", emit_res_struct_expr(target, ctx, spec), zig_struct_field(field))
        }
        _ => "unreachable".to_string(),
    }
}

pub fn emit_int128_expr(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    let ov_ref = ctx
        .ov_var
        .map(|v| format!("&{}", v))
        .unwrap_or_else(|| "null".to_string());
    match &e.kind {
        ExprKind::IntLit(n) => format!("@as(i128, {})", n),
        ExprKind::Ident { name, .. } => {
            if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                format!("@as(i128, {})", bv.zig_ident)
            } else {
                format!("@as(i128, {})", zig_struct_field(name))
            }
        }
        ExprKind::Field { target, field, .. } => {
            let base = emit_res_struct_expr(target, ctx, spec);
            format!("@as(i128, {}.{})", base, zig_struct_field(field))
        }
        ExprKind::Unary { op: UnaryOp::Neg, operand } => {
            format!("checkedNeg({}, {})", emit_int128_expr(operand, ctx, spec), ov_ref)
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = emit_int128_expr(lhs, ctx, spec);
            let r = emit_int128_expr(rhs, ctx, spec);
            match op {
                BinaryOp::Add => format!("checkedAdd({}, {}, {})", l, r, ov_ref),
                BinaryOp::Sub => format!("checkedSub({}, {}, {})", l, r, ov_ref),
                BinaryOp::Mul => format!("checkedMul({}, {}, {})", l, r, ov_ref),
                _ => "0".to_string(),
            }
        }
        _ => "0".to_string(),
    }
}

pub fn emit_i64_expr(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => format!("@as(i64, {})", n),
        ExprKind::Ident { name, .. } => {
            if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                bv.zig_ident.clone()
            } else {
                zig_struct_field(name)
            }
        }
        ExprKind::Field { target, field, .. } => {
            let base = emit_res_struct_expr(target, ctx, spec);
            format!("{}.{}", base, zig_struct_field(field))
        }
        _ => {
            let ov_ref = ctx
                .ov_var
                .map(|v| format!("&{}", v))
                .unwrap_or_else(|| "null".to_string());
            format!("checkedToI64({}, {})", emit_int128_expr(e, ctx, spec), ov_ref)
        }
    }
}

/// Typed value emitter for `Assign`, `Create`, `Upsert`, `Return`, and `Call` arguments.
pub fn emit_typed_value_expr(e: &Expr, expected_ty: &ValueType, ctx: &ExprCtx, spec: &Spec) -> String {
    match expected_ty {
        ValueType::Int => emit_i64_expr(e, ctx, spec),
        ValueType::Bool => emit_bool_expr(e, ctx, spec),
        ValueType::State { .. } => emit_state_expr(e, ctx, spec),
        ValueType::Key | ValueType::Actor => emit_str_id_expr(e, ctx, spec),
        ValueType::Resource { .. } => {
            // Note: callers wanting struct value vs `.id` select explicitly; this returns struct value (`*T` deref'd or `T`).
            if let ExprKind::Ident { name, .. } = &e.kind {
                if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                    if bv.is_ptr {
                        return format!("{}.*", bv.zig_ident);
                    }
                    return bv.zig_ident.clone();
                }
            }
            emit_res_struct_expr(e, ctx, spec)
        }
        ValueType::Unknown => match infer_expr_type(e, ctx.vars, spec) {
            ValueType::Int => emit_i64_expr(e, ctx, spec),
            ValueType::Bool => emit_bool_expr(e, ctx, spec),
            ValueType::State { .. } => emit_state_expr(e, ctx, spec),
            _ => emit_str_id_expr(e, ctx, spec),
        },
    }
}

pub fn emit_bool_expr(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    match &e.kind {
        ExprKind::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        ExprKind::Ident { name, .. } => {
            if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                bv.zig_ident.clone()
            } else {
                zig_struct_field(name)
            }
        }
        ExprKind::Field { target, field, .. } => {
            format!("{}.{}", emit_res_struct_expr(target, ctx, spec), zig_struct_field(field))
        }
        ExprKind::InGroup {
            actor,
            group_name,
            ..
        } => {
            format!(
                "self.checkGroup({}, {}, .{}, {})",
                emit_str_id_expr(actor, ctx, spec),
                ctx.caller_actor_expr,
                zig_enum_member(group_name),
                ctx.jwt_groups_expr
            )
        }
        ExprKind::RelCall {
            name,
            arg0,
            arg1,
            ..
        } => {
            format!(
                "(self.checkRel_{}(arena, {}, {}, {}) catch false)",
                fn_slug(name),
                ctx.tx_conn_expr,
                emit_str_id_expr(arg0, ctx, spec),
                emit_str_id_expr(arg1, ctx, spec)
            )
        }
        ExprKind::Unary {
            op: UnaryOp::Not,
            operand,
        } => format!("!({})", emit_bool_expr(operand, ctx, spec)),
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And => format!(
                "(({}) and ({}))",
                emit_bool_expr(lhs, ctx, spec),
                emit_bool_expr(rhs, ctx, spec)
            ),
            BinaryOp::Or => format!(
                "(({}) or ({}))",
                emit_bool_expr(lhs, ctx, spec),
                emit_bool_expr(rhs, ctx, spec)
            ),
            BinaryOp::Implies => format!(
                "(!({}) or ({}))",
                emit_bool_expr(lhs, ctx, spec),
                emit_bool_expr(rhs, ctx, spec)
            ),
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let l = emit_int128_expr(lhs, ctx, spec);
                let r = emit_int128_expr(rhs, ctx, spec);
                let sym = match op {
                    BinaryOp::Lt => "<",
                    BinaryOp::Le => "<=",
                    BinaryOp::Gt => ">",
                    BinaryOp::Ge => ">=",
                    _ => unreachable!(),
                };
                format!("({} {} {})", l, sym, r)
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                let lty = infer_expr_type(lhs, ctx.vars, spec);
                let rty = infer_expr_type(rhs, ctx.vars, spec);
                let ty = if lty != ValueType::Unknown { lty } else { rty };
                let is_eq = *op == BinaryOp::Eq;
                match ty {
                    ValueType::Int => {
                        let l = emit_int128_expr(lhs, ctx, spec);
                        let r = emit_int128_expr(rhs, ctx, spec);
                        if is_eq {
                            format!("({} == {})", l, r)
                        } else {
                            format!("({} != {})", l, r)
                        }
                    }
                    ValueType::Bool => {
                        let l = emit_bool_expr(lhs, ctx, spec);
                        let r = emit_bool_expr(rhs, ctx, spec);
                        if is_eq {
                            format!("({} == {})", l, r)
                        } else {
                            format!("({} != {})", l, r)
                        }
                    }
                    ValueType::State { .. } => {
                        let l = emit_state_expr(lhs, ctx, spec);
                        let r = emit_state_expr(rhs, ctx, spec);
                        if is_state_lit(rhs) && !is_state_lit(lhs) {
                            if is_eq {
                                format!("{}.matches({})", l, r)
                            } else {
                                format!("!{}.matches({})", l, r)
                            }
                        } else if is_state_lit(lhs) && !is_state_lit(rhs) {
                            if is_eq {
                                format!("{}.matches({})", r, l)
                            } else {
                                format!("!{}.matches({})", r, l)
                            }
                        } else if is_eq {
                            format!("({} == {})", l, r)
                        } else {
                            format!("({} != {})", l, r)
                        }
                    }
                    _ => {
                        let l = emit_str_id_expr(lhs, ctx, spec);
                        let r = emit_str_id_expr(rhs, ctx, spec);
                        if is_eq {
                            format!("std.mem.eql(u8, {}, {})", l, r)
                        } else {
                            format!("!std.mem.eql(u8, {}, {})", l, r)
                        }
                    }
                }
            }
            _ => "false".to_string(),
        },
        ExprKind::Quant { .. } => emit_quant_sql_call(e, ctx, spec),
        _ => "false".to_string(),
    }
}

/* ==================== 3. SQL Quantifier Compiler (`forall` / `exists`) ==================== */

#[derive(Clone)]
struct QuantAlias {
    bspec_var: String,
    res_name: String,
    sql_alias: String,
}

struct SqlBuilder<'a, 'b> {
    ctx: &'a ExprCtx<'b>,
    spec: &'a Spec,
    qvars: Vec<QuantAlias>,
    params: Vec<String>,
    next_alias: usize,
}

impl<'a, 'b> SqlBuilder<'a, 'b> {
    fn add_param(&mut self, zig_str_expr: String) -> String {
        self.params.push(zig_str_expr);
        format!("${}", self.params.len())
    }

    fn find_qvar(&self, name: &str) -> Option<&QuantAlias> {
        self.qvars.iter().rev().find(|q| q.bspec_var == name)
    }

    fn infer_sql_expr_type(&self, e: &Expr) -> ValueType {
        if e.ty != ValueType::Unknown {
            return e.ty.clone();
        }
        match &e.kind {
            ExprKind::IntLit(_) => ValueType::Int,
            ExprKind::BoolLit(_) => ValueType::Bool,
            ExprKind::Ident {
                name,
                state_res_idx,
                system_idx,
                ..
            } => {
                if let Some(ri) = state_res_idx {
                    return ValueType::State { res_idx: *ri };
                }
                if system_idx.is_some() {
                    return ValueType::Actor;
                }
                if let Some(qa) = self.find_qvar(name) {
                    let ri = self.spec.resources.iter().position(|r| r.name == qa.res_name);
                    return ValueType::Resource {
                        name: qa.res_name.clone(),
                        res_idx: ri,
                    };
                }
                infer_expr_type(e, self.ctx.vars, self.spec)
            }
            ExprKind::Field {
                target,
                field,
                res_idx,
                ..
            } => {
                if field == "id" {
                    return ValueType::Key;
                }
                if field == "version" {
                    return ValueType::Int;
                }
                let r_opt = res_idx
                    .and_then(|ri| self.spec.resources.get(ri))
                    .or_else(|| match self.infer_sql_expr_type(target) {
                        ValueType::Resource { name, .. } => {
                            self.spec.resources.iter().find(|r| r.name == name)
                        }
                        _ => None,
                    });
                if let Some(r) = r_opt {
                    if field == "state" && !r.states.is_empty() {
                        if let Some(ri) = self.spec.resources.iter().position(|x| x.name == r.name) {
                            return ValueType::State { res_idx: ri };
                        }
                    }
                    if let Some(f) = r.fields.iter().find(|f| f.name == *field) {
                        return f.ty.clone();
                    }
                }
                ValueType::Unknown
            }
            ExprKind::Unary { op: UnaryOp::Neg, .. } => ValueType::Int,
            ExprKind::Binary {
                op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul,
                ..
            } => ValueType::Int,
            _ => ValueType::Bool,
        }
    }

    fn expr_uses_qvar(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Ident { name, .. } => self.find_qvar(name).is_some(),
            ExprKind::Field { target, .. } => self.expr_uses_qvar(target),
            ExprKind::Unary { operand, .. } => self.expr_uses_qvar(operand),
            ExprKind::Binary { lhs, rhs, .. } => self.expr_uses_qvar(lhs) || self.expr_uses_qvar(rhs),
            ExprKind::InGroup { actor, .. } => self.expr_uses_qvar(actor),
            ExprKind::RelCall { arg0, arg1, .. } => {
                self.expr_uses_qvar(arg0) || self.expr_uses_qvar(arg1)
            }
            ExprKind::Quant { .. } => true,
            _ => false,
        }
    }

    fn emit_sql_num(&mut self, e: &Expr) -> String {
        if !self.expr_uses_qvar(e) {
            match &e.kind {
                ExprKind::IntLit(n) => return format!("({}::numeric)", n),
                _ => {
                    let i128_s = emit_int128_expr(e, self.ctx, self.spec);
                    let p = self.add_param(format!("fmtInt128(arena, {})", i128_s));
                    return format!("({}::numeric)", p);
                }
            }
        }
        match &e.kind {
            ExprKind::IntLit(n) => format!("({}::numeric)", n),
            ExprKind::Field { target, field, .. } => {
                if let ExprKind::Ident { name, .. } = &target.kind {
                    if let Some(qa) = self.find_qvar(name) {
                        return format!(
                            "(\\\"{}\\\".{}::numeric)",
                            qa.sql_alias,
                            sql_zig_quote(field)
                        );
                    }
                }
                "0::numeric".to_string()
            }
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => format!("(-({}))", self.emit_sql_num(operand)),
            ExprKind::Binary { op, lhs, rhs } => {
                let l = self.emit_sql_num(lhs);
                let r = self.emit_sql_num(rhs);
                match op {
                    BinaryOp::Add => format!("({} + {})", l, r),
                    BinaryOp::Sub => format!("({} - {})", l, r),
                    BinaryOp::Mul => format!("({} * {})", l, r),
                    _ => "0::numeric".to_string(),
                }
            }
            _ => "0::numeric".to_string(),
        }
    }

    fn emit_sql_text(&mut self, e: &Expr) -> String {
        if !self.expr_uses_qvar(e) {
            if let ExprKind::Ident {
                state_res_idx: Some(ri),
                state_val_idx: Some(si),
                ..
            } = &e.kind
            {
                let st = &self.spec.resources[*ri].states[*si];
                return format!("'{}'", st.replace('\'', "''"));
            }
            let zig_s = emit_str_id_expr(e, self.ctx, self.spec);
            return self.add_param(zig_s);
        }
        match &e.kind {
            ExprKind::Ident { name, .. } => {
                if let Some(qa) = self.find_qvar(name) {
                    return format!("\\\"{}\\\".\\\"id\\\"", qa.sql_alias);
                }
                "''".to_string()
            }
            ExprKind::Field { target, field, .. } => {
                if let ExprKind::Ident { name, .. } = &target.kind {
                    if let Some(qa) = self.find_qvar(name) {
                        return format!("\\\"{}\\\".{}", qa.sql_alias, sql_zig_quote(field));
                    }
                }
                "''".to_string()
            }
            _ => "''".to_string(),
        }
    }

    fn emit_sql_bool(&mut self, e: &Expr) -> String {
        if !self.expr_uses_qvar(e) && !matches!(e.kind, ExprKind::Quant { .. }) {
            let zb = emit_bool_expr(e, self.ctx, self.spec);
            let p = self.add_param(format!("fmtBool({})", zb));
            return format!("({}::boolean)", p);
        }
        match &e.kind {
            ExprKind::BoolLit(b) => if *b { "TRUE" } else { "FALSE" }.to_string(),
            ExprKind::Field { target, field, .. } => {
                if let ExprKind::Ident { name, .. } = &target.kind {
                    if let Some(qa) = self.find_qvar(name) {
                        return format!("\\\"{}\\\".{}", qa.sql_alias, sql_zig_quote(field));
                    }
                }
                "FALSE".to_string()
            }
            ExprKind::Unary {
                op: UnaryOp::Not,
                operand,
            } => format!("(NOT ({}))", self.emit_sql_bool(operand)),
            ExprKind::InGroup {
                actor,
                group_name,
                group_idx,
            } => {
                let actor_col = self.emit_sql_text(actor);
                let gidx_opt = group_idx.or_else(|| {
                    self.spec.groups.iter().position(|g| g.name == *group_name)
                });
                let mut parts = Vec::new();
                if let Some(want_gi) = gidx_opt {
                    // Check systems whose declared groups imply `want_gi`
                    let mut sys_lits = Vec::new();
                    for sys in &self.spec.systems {
                        let matches_sys = sys.group_idxs.iter().any(|&sg| {
                            sg == want_gi
                                || self
                                    .spec
                                    .group_closure
                                    .get(sg)
                                    .and_then(|row| row.get(want_gi))
                                    .copied()
                                    .unwrap_or(false)
                        });
                        if matches_sys {
                            sys_lits.push(format!("'{}'", sys.name.replace('\'', "''")));
                        }
                    }
                    if !sys_lits.is_empty() {
                        parts.push(format!("({} IN ({}))", actor_col, sys_lits.join(", ")));
                    }
                }
                // Also if `actor_col` equals the current HTTP caller AND the caller has `group_name` via JWT
                let caller_in_grp = format!(
                    "self.checkGroup({}, {}, .{}, {})",
                    self.ctx.caller_actor_expr,
                    self.ctx.caller_actor_expr,
                    zig_enum_member(group_name),
                    self.ctx.jwt_groups_expr
                );
                let p_in = self.add_param(format!("fmtBool({})", caller_in_grp));
                let p_act = self.add_param(self.ctx.caller_actor_expr.to_string());
                parts.push(format!("(({}::boolean) AND {} <> '' AND {} = {})", p_in, p_act, actor_col, p_act));
                format!("({})", parts.join(" OR "))
            }
            ExprKind::RelCall {
                name,
                arg0,
                arg1,
                ..
            } => {
                let a0 = self.emit_sql_text(arg0);
                let a1 = self.emit_sql_text(arg1);
                let rel_tbl = format!("\\\"rel_{}\\\"", sql_raw_ident(name));
                format!(
                    "EXISTS (SELECT 1 FROM {} WHERE \\\"left_id\\\" = {} AND \\\"right_id\\\" = {})",
                    rel_tbl, a0, a1
                )
            }
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinaryOp::And => format!(
                    "(({}) AND ({}))",
                    self.emit_sql_bool(lhs),
                    self.emit_sql_bool(rhs)
                ),
                BinaryOp::Or => format!(
                    "(({}) OR ({}))",
                    self.emit_sql_bool(lhs),
                    self.emit_sql_bool(rhs)
                ),
                BinaryOp::Implies => format!(
                    "((NOT ({})) OR ({}))",
                    self.emit_sql_bool(lhs),
                    self.emit_sql_bool(rhs)
                ),
                BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                    let l = self.emit_sql_num(lhs);
                    let r = self.emit_sql_num(rhs);
                    let sym = match op {
                        BinaryOp::Lt => "<",
                        BinaryOp::Le => "<=",
                        BinaryOp::Gt => ">",
                        BinaryOp::Ge => ">=",
                        _ => unreachable!(),
                    };
                    format!("({} {} {})", l, sym, r)
                }
                BinaryOp::Eq | BinaryOp::Neq => {
                    let lty = self.infer_sql_expr_type(lhs);
                    let rty = self.infer_sql_expr_type(rhs);
                    let ty = if lty != ValueType::Unknown { lty } else { rty };
                    let is_eq = *op == BinaryOp::Eq;
                    match ty {
                        ValueType::Int => {
                            let l = self.emit_sql_num(lhs);
                            let r = self.emit_sql_num(rhs);
                            if is_eq {
                                format!("({} = {})", l, r)
                            } else {
                                format!("({} <> {})", l, r)
                            }
                        }
                        ValueType::Bool => {
                            let l = self.emit_sql_bool(lhs);
                            let r = self.emit_sql_bool(rhs);
                            if is_eq {
                                format!("({} = {})", l, r)
                            } else {
                                format!("({} <> {})", l, r)
                            }
                        }
                        ValueType::State { res_idx } => {
                            let res = &self.spec.resources[res_idx];
                            // Honor `state_parent_map` when comparing against a state literal
                            if let ExprKind::Ident {
                                state_val_idx: Some(si),
                                ..
                            } = &rhs.kind
                            {
                                if !is_state_lit(lhs) {
                                    let col = self.emit_sql_text(lhs);
                                    let matches: Vec<String> = matching_state_indices(res, *si)
                                        .into_iter()
                                        .map(|idx| format!("'{}'", res.states[idx].replace('\'', "''")))
                                        .collect();
                                    return if is_eq {
                                        format!("({} IN ({}))", col, matches.join(", "))
                                    } else {
                                        format!("({} NOT IN ({}))", col, matches.join(", "))
                                    };
                                }
                            }
                            if let ExprKind::Ident {
                                state_val_idx: Some(si),
                                ..
                            } = &lhs.kind
                            {
                                if !is_state_lit(rhs) {
                                    let col = self.emit_sql_text(rhs);
                                    let matches: Vec<String> = matching_state_indices(res, *si)
                                        .into_iter()
                                        .map(|idx| format!("'{}'", res.states[idx].replace('\'', "''")))
                                        .collect();
                                    return if is_eq {
                                        format!("({} IN ({}))", col, matches.join(", "))
                                    } else {
                                        format!("({} NOT IN ({}))", col, matches.join(", "))
                                    };
                                }
                            }
                            let l = self.emit_sql_text(lhs);
                            let r = self.emit_sql_text(rhs);
                            if is_eq {
                                format!("({} = {})", l, r)
                            } else {
                                format!("({} <> {})", l, r)
                            }
                        }
                        _ => {
                            let l = self.emit_sql_text(lhs);
                            let r = self.emit_sql_text(rhs);
                            if is_eq {
                                format!("({} = {})", l, r)
                            } else {
                                format!("({} <> {})", l, r)
                            }
                        }
                    }
                }
                _ => "FALSE".to_string(),
            },
            ExprKind::Quant {
                is_forall,
                var_name,
                res_name,
                body,
                ..
            } => self.emit_quant_subquery(*is_forall, var_name, res_name, body),
            _ => "FALSE".to_string(),
        }
    }

    fn emit_quant_subquery(
        &mut self,
        is_forall: bool,
        var_name: &str,
        res_name: &str,
        body: &Expr,
    ) -> String {
        let alias = format!("_q{}", self.next_alias);
        self.next_alias += 1;
        let tbl = sql_zig_quote(res_name);
        self.qvars.push(QuantAlias {
            bspec_var: var_name.to_string(),
            res_name: res_name.to_string(),
            sql_alias: alias.clone(),
        });
        let cond_sql = self.emit_sql_bool(body);
        self.qvars.pop();
        if is_forall {
            format!(
                "NOT EXISTS (SELECT 1 FROM {} \\\"{}\\\" WHERE NOT ({}))",
                tbl, alias, cond_sql
            )
        } else {
            format!(
                "EXISTS (SELECT 1 FROM {} \\\"{}\\\" WHERE ({}))",
                tbl, alias, cond_sql
            )
        }
    }
}

pub fn emit_quant_sql_call(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    let mut builder = SqlBuilder {
        ctx,
        spec,
        qvars: Vec::new(),
        params: Vec::new(),
        next_alias: 0,
    };
    let sub = match &e.kind {
        ExprKind::Quant {
            is_forall,
            var_name,
            res_name,
            body,
            ..
        } => builder.emit_quant_subquery(*is_forall, var_name, res_name, body),
        _ => builder.emit_sql_bool(e),
    };
    let sql = format!("SELECT ({})", sub);
    let params_str = if builder.params.is_empty() {
        "&.{}".to_string()
    } else {
        format!("&.{{ {} }}", builder.params.join(", "))
    };
    format!(
        "self.evalSqlBool(arena, {}, \"{}\", {})",
        ctx.tx_conn_expr, sql, params_str
    )
}
