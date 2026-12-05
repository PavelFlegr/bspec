use std::cell::Cell;

use crate::ast::*;

use super::naming::*;

struct PermScope<'a> {
    nf_var: &'a str,
    seq: Cell<usize>,
}

impl<'a> PermScope<'a> {
    fn next_id(&self) -> usize {
        let id = self.seq.get();
        self.seq.set(id + 1);
        id
    }
}

fn wrap_perm_atomic(perm: Option<&PermScope>, can_fail: bool, inner: String) -> String {
    let Some(ps) = perm else {
        return inner;
    };
    if !can_fail {
        return inner;
    }
    let id = ps.next_id();
    let nf = ps.nf_var;
    format!(
        "blk_ap_{id}: {{ const __snf_{id} = {nf}; {nf} = false; const __apv_{id} = {inner}; const __apnf_{id} = {nf}; {nf} = __snf_{id}; break :blk_ap_{id} (!__apnf_{id} and __apv_{id}); }}"
    )
}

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
    pub caller_is_system_expr: &'a str,
    pub jwt_groups_expr: &'a str,
    pub ov_var: Option<&'a str>,
    pub eval_err_var: Option<&'a str>,
    pub use_zig_try: bool,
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
        ExprKind::Unary {
            op: UnaryOp::Neg, ..
        } => true,
        ExprKind::Unary {
            op: UnaryOp::Not,
            operand,
        } => expr_needs_overflow_flag(operand),
        ExprKind::Field { target, .. } => expr_needs_overflow_flag(target),
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => true,
            _ => expr_needs_overflow_flag(lhs) || expr_needs_overflow_flag(rhs),
        },
        ExprKind::InGroup { actor, .. } => expr_needs_overflow_flag(actor),
        ExprKind::RelCall { arg0, arg1, .. } => {
            expr_needs_overflow_flag(arg0) || expr_needs_overflow_flag(arg1)
        }
        ExprKind::Quant { body, .. } => expr_needs_overflow_flag(body),
        _ => false,
    }
}

/// Returns true if evaluating `e` in Zig can fail with `TxFail.Db` or `TxFail.NotFound`
/// (from SQL quantifiers, relation lookups, or loading a referenced resource via `ref`).
pub fn expr_can_fail(e: &Expr, as_resource_struct: bool) -> bool {
    if as_resource_struct && matches!(e.kind, ExprKind::Field { .. }) {
        return true;
    }
    match &e.kind {
        ExprKind::Quant { .. } | ExprKind::RelCall { .. } => true,
        ExprKind::Field { target, .. } => {
            matches!(target.kind, ExprKind::Field { .. }) || expr_can_fail(target, false)
        }
        ExprKind::Unary { operand, .. } => expr_can_fail(operand, false),
        ExprKind::Binary { lhs, rhs, .. } => expr_can_fail(lhs, false) || expr_can_fail(rhs, false),
        ExprKind::InGroup { actor, .. } => expr_can_fail(actor, false),
        _ => false,
    }
}

fn resolve_target_res<'a>(
    target: &Expr,
    res_idx: Option<usize>,
    vars: &[BoundVar],
    spec: &'a Spec,
) -> Option<&'a ResourceDecl> {
    res_idx
        .and_then(|ri| spec.resources.get(ri))
        .or_else(|| match infer_expr_type(target, vars, spec) {
            ValueType::Resource { name, .. } => spec.resources.iter().find(|r| r.name == name),
            _ => None,
        })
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
            if let Some(r) = resolve_target_res(target, *res_idx, vars, spec) {
                if field == "state" && !r.states.is_empty() {
                    if let Some(ri) = spec.resources.iter().position(|x| x.name == r.name) {
                        return ValueType::State { res_idx: ri };
                    }
                }
                if let Some(f) = r.fields.iter().find(|f| f.name == *field) {
                    return f.ty.clone();
                }
            }
            if field == "id" {
                return ValueType::Key;
            }
            if field == "version" {
                return ValueType::Int;
            }
            ValueType::Unknown
        }
        ExprKind::Unary {
            op: UnaryOp::Neg, ..
        } => ValueType::Int,
        ExprKind::Unary {
            op: UnaryOp::Not, ..
        }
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
    matches!(
        e.kind,
        ExprKind::Ident {
            state_val_idx: Some(_),
            ..
        }
    )
}

fn is_system_lit(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::Ident {
            system_idx: Some(_),
            ..
        }
    )
}

fn is_caller_actor_var(e: &Expr, ctx: &ExprCtx) -> bool {
    if ctx.caller_actor_expr.is_empty() || ctx.caller_actor_expr == "\"\"" {
        return false;
    }
    if let ExprKind::Ident {
        name,
        system_idx: None,
        state_val_idx: None,
        ..
    } = &e.kind
    {
        if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
            return bv.zig_ident == ctx.caller_actor_expr;
        }
    }
    false
}

/* ==================== 1. Pure In-Memory Rule Emitter (`validate()`) ==================== */

fn infer_rule_expr_type(
    e: &Expr,
    var_name: &str,
    r: &ResourceDecl,
    ridx: usize,
    spec: &Spec,
) -> ValueType {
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
                    if field == "state" && !r.states.is_empty() {
                        return ValueType::State { res_idx: ridx };
                    }
                    if let Some(f) = r.fields.iter().find(|f| f.name == *field) {
                        return f.ty.clone();
                    }
                    if field == "id" {
                        return ValueType::Key;
                    }
                    if field == "version" {
                        return ValueType::Int;
                    }
                }
            }
            ValueType::Unknown
        }
        ExprKind::Unary {
            op: UnaryOp::Neg, ..
        } => ValueType::Int,
        _ => ValueType::Bool,
    }
}

fn emit_rule_int128(
    e: &Expr,
    var_name: &str,
    r: &ResourceDecl,
    ov_var: &str,
    spec: &Spec,
) -> Option<String> {
    match &e.kind {
        ExprKind::IntLit(n) => Some(format!("@as(i128, {})", n)),
        ExprKind::Field { target, field, .. } => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if name == var_name {
                    if let Some(rf) = find_resource_field(r, field) {
                        if rf.decl.ty == ValueType::Int {
                            return Some(format!("@as(i128, self.{})", rf.zig_field));
                        }
                        return None;
                    }
                    if field == "version" {
                        return Some("@as(i128, self.version)".to_string());
                    }
                }
            }
            None
        }
        ExprKind::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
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
                state_enum_member(rr, &rr.states[*si])
            ))
        }
        ExprKind::Field { target, field, .. } => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if name == var_name {
                    if field == "state" && !r.states.is_empty() {
                        return Some("self.state".to_string());
                    }
                    if let Some(rf) = find_resource_field(r, field) {
                        if matches!(rf.decl.ty, ValueType::State { .. }) {
                            return Some(format!("self.{}", rf.zig_field));
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn emit_rule_str_id(e: &Expr, var_name: &str, r: &ResourceDecl, spec: &Spec) -> Option<String> {
    match &e.kind {
        ExprKind::Ident {
            name, system_idx, ..
        } => {
            if let Some(si) = system_idx {
                return Some(format!(
                    "SYSTEM_{}",
                    sys_screaming_ident(spec, &spec.systems[*si].name)
                ));
            }
            if name == var_name {
                return Some("self.id".to_string());
            }
            None
        }
        ExprKind::Field { target, field, .. } => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if name == var_name {
                    if let Some(rf) = find_resource_field(r, field) {
                        if matches!(
                            rf.decl.ty,
                            ValueType::Key | ValueType::Actor | ValueType::Resource { .. }
                        ) {
                            return Some(format!("self.{}", rf.zig_field));
                        }
                        return None;
                    }
                    if field == "id" {
                        return Some("self.id".to_string());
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
                if name == var_name {
                    if let Some(rf) = find_resource_field(r, field) {
                        if rf.decl.ty == ValueType::Bool {
                            return Some(format!("self.{}", rf.zig_field));
                        }
                    }
                }
            }
            None
        }
        ExprKind::Unary {
            op: UnaryOp::Not,
            operand,
        } => {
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
                    ValueType::Unknown | ValueType::List { .. } => None,
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/* ==================== 2. Runtime Expression Emitter (Permissions & Action/Event Bodies) ==================== */

/// Emits a Zig struct value/pointer expression for `e` of `ValueType::Resource`.
/// When `e` is a `ref` field (`a.b` or `a.b.c`), loads the referenced row from PostgreSQL via `self.load_<res>`.
pub fn emit_res_struct_expr(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    emit_res_struct_expr_inner(e, ctx, None, spec)
}

fn emit_res_struct_expr_inner(
    e: &Expr,
    ctx: &ExprCtx,
    perm: Option<&PermScope>,
    spec: &Spec,
) -> String {
    match &e.kind {
        ExprKind::Ident { name, .. } => {
            if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                return bv.zig_ident.clone();
            }
            zig_struct_field(name)
        }
        ExprKind::Field { .. } => {
            if let ValueType::Resource { name: rname, .. } = infer_expr_type(e, ctx.vars, spec) {
                let slug = res_sql_table(spec, &rname);
                let rp = res_type_ident(spec, &rname);
                let fk_id = emit_str_id_expr_inner(e, ctx, perm, spec);
                if ctx.use_zig_try {
                    return format!(
                        "(self.load_{}(arena, {}, {}) catch |__le| switch (__le) {{ error.NotFound => return false, else => return pg.PgError.QueryError }})",
                        slug, ctx.tx_conn_expr, fk_id
                    );
                } else if let Some(ps) = perm {
                    // Inside a `permission`, missing `ref` targets evaluate the enclosing atomic
                    // predicate to `false` rather than aborting the whole action with 404 NotFound;
                    // real DB/OOM errors still record `__perm_ee` -> 503 ResourceUnavailable.
                    let lid = ps.next_id();
                    if let Some(ev) = ctx.eval_err_var {
                        return format!(
                            "(self.load_{slug}(arena, {}, {fk_id}) catch |__le| blk_ld_{lid}: {{ if (__le == TxFail.NotFound) {{ {} = true; }} else if ({ev} == null) {{ {ev} = __le; }} break :blk_ld_{lid} {rp}{{}}; }})",
                            ctx.tx_conn_expr, ps.nf_var
                        );
                    }
                    return format!(
                        "(self.load_{slug}(arena, {}, {fk_id}) catch |__le| blk_ld_{lid}: {{ if (__le == TxFail.NotFound) {{ {} = true; }} break :blk_ld_{lid} {rp}{{}}; }})",
                        ctx.tx_conn_expr, ps.nf_var
                    );
                } else if let Some(ev) = ctx.eval_err_var {
                    return format!(
                        "(self.load_{}(arena, {}, {}) catch |__le| blk_ld: {{ if ({} == null) {} = __le; break :blk_ld {}{{}}; }})",
                        slug, ctx.tx_conn_expr, fk_id, ev, ev, rp
                    );
                } else {
                    return format!(
                        "(self.load_{}(arena, {}, {}) catch {}{{}})",
                        slug, ctx.tx_conn_expr, fk_id, rp
                    );
                }
            }
            emit_str_id_expr_inner(e, ctx, perm, spec)
        }
        _ => emit_str_id_expr_inner(e, ctx, perm, spec),
    }
}

fn target_zig_field(target: &Expr, res_idx: Option<usize>, field: &str, ctx: &ExprCtx, spec: &Spec) -> String {
    if let Some(r) = resolve_target_res(target, res_idx, ctx.vars, spec) {
        return res_field_zig_ident(r, field);
    }
    zig_struct_field(field)
}

pub fn emit_str_id_expr(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    emit_str_id_expr_inner(e, ctx, None, spec)
}

fn emit_str_id_expr_inner(
    e: &Expr,
    ctx: &ExprCtx,
    perm: Option<&PermScope>,
    spec: &Spec,
) -> String {
    match &e.kind {
        ExprKind::Ident {
            name,
            system_idx,
            state_res_idx,
            state_val_idx,
        } => {
            if let Some(si) = system_idx {
                return format!("SYSTEM_{}", sys_screaming_ident(spec, &spec.systems[*si].name));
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
        ExprKind::Field {
            target,
            field,
            res_idx,
            ..
        } => {
            let base = emit_res_struct_expr_inner(target, ctx, perm, spec);
            let r_opt = resolve_target_res(target, *res_idx, ctx.vars, spec);
            if let Some(r) = r_opt {
                if field == "state" && !r.states.is_empty() {
                    return format!("{}.state.asStr()", base);
                }
                if let Some(rf) = find_resource_field(r, field) {
                    return match rf.decl.ty {
                        ValueType::Int => format!("fmtInt(arena, {}.{})", base, rf.zig_field),
                        ValueType::Bool => format!("fmtBool({}.{})", base, rf.zig_field),
                        ValueType::State { .. } => format!("{}.{}.asStr()", base, rf.zig_field),
                        _ => format!("{}.{}", base, rf.zig_field),
                    };
                }
            }
            if field == "id" {
                return format!("{}.id", base);
            }
            let zf = target_zig_field(target, *res_idx, field, ctx, spec);
            let fty = infer_expr_type(e, ctx.vars, spec);
            match fty {
                ValueType::Int => format!("fmtInt(arena, {}.{})", base, zf),
                ValueType::Bool => format!("fmtBool({}.{})", base, zf),
                ValueType::State { .. } => format!("{}.{}.asStr()", base, zf),
                _ => format!("{}.{}", base, zf),
            }
        }
        _ => match infer_expr_type(e, ctx.vars, spec) {
            ValueType::Int => format!("fmtInt(arena, {})", emit_i64_expr_inner(e, ctx, perm, spec)),
            ValueType::Bool => format!("fmtBool({})", emit_bool_expr_inner(e, ctx, perm, false, spec)),
            ValueType::State { .. } => format!("({}).asStr()", emit_state_expr_inner(e, ctx, perm, spec)),
            _ => "\"\"".to_string(),
        },
    }
}

pub fn emit_state_expr(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    emit_state_expr_inner(e, ctx, None, spec)
}

fn emit_state_expr_inner(
    e: &Expr,
    ctx: &ExprCtx,
    perm: Option<&PermScope>,
    spec: &Spec,
) -> String {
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
                    state_enum_member(rr, &rr.states[*si])
                );
            }
            if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                return bv.zig_ident.clone();
            }
            zig_struct_field(name)
        }
        ExprKind::Field {
            target,
            field,
            res_idx,
            ..
        } => {
            let base = emit_res_struct_expr_inner(target, ctx, perm, spec);
            let zf = target_zig_field(target, *res_idx, field, ctx, spec);
            format!("{}.{}", base, zf)
        }
        _ => "unreachable".to_string(),
    }
}

fn emit_int128_expr_inner(
    e: &Expr,
    ctx: &ExprCtx,
    perm: Option<&PermScope>,
    spec: &Spec,
) -> String {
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
        ExprKind::Field {
            target,
            field,
            res_idx,
            ..
        } => {
            let base = emit_res_struct_expr_inner(target, ctx, perm, spec);
            let zf = target_zig_field(target, *res_idx, field, ctx, spec);
            format!("@as(i128, {}.{})", base, zf)
        }
        ExprKind::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            format!(
                "checkedNeg({}, {})",
                emit_int128_expr_inner(operand, ctx, perm, spec),
                ov_ref
            )
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = emit_int128_expr_inner(lhs, ctx, perm, spec);
            let r = emit_int128_expr_inner(rhs, ctx, perm, spec);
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
    emit_i64_expr_inner(e, ctx, None, spec)
}

fn emit_i64_expr_inner(
    e: &Expr,
    ctx: &ExprCtx,
    perm: Option<&PermScope>,
    spec: &Spec,
) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => format!("@as(i64, {})", n),
        ExprKind::Ident { name, .. } => {
            if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                bv.zig_ident.clone()
            } else {
                zig_struct_field(name)
            }
        }
        ExprKind::Field {
            target,
            field,
            res_idx,
            ..
        } => {
            let base = emit_res_struct_expr_inner(target, ctx, perm, spec);
            let zf = target_zig_field(target, *res_idx, field, ctx, spec);
            format!("{}.{}", base, zf)
        }
        _ => {
            let ov_ref = ctx
                .ov_var
                .map(|v| format!("&{}", v))
                .unwrap_or_else(|| "null".to_string());
            format!(
                "checkedToI64({}, {})",
                emit_int128_expr_inner(e, ctx, perm, spec),
                ov_ref
            )
        }
    }
}

/// Typed value emitter for `Assign`, `Create`, `Upsert`, `Return`, and `Call` arguments.
pub fn emit_typed_value_expr(
    e: &Expr,
    expected_ty: &ValueType,
    ctx: &ExprCtx,
    spec: &Spec,
) -> String {
    match expected_ty {
        ValueType::Int => emit_i64_expr(e, ctx, spec),
        ValueType::Bool => emit_bool_expr(e, ctx, spec),
        ValueType::State { .. } => emit_state_expr(e, ctx, spec),
        ValueType::Key | ValueType::Actor => emit_str_id_expr(e, ctx, spec),
        ValueType::Resource { .. } => {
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
        ValueType::Unknown | ValueType::List { .. } => match infer_expr_type(e, ctx.vars, spec) {
            ValueType::Int => emit_i64_expr(e, ctx, spec),
            ValueType::Bool => emit_bool_expr(e, ctx, spec),
            ValueType::State { .. } => emit_state_expr(e, ctx, spec),
            _ => emit_str_id_expr(e, ctx, spec),
        },
    }
}

pub fn emit_bool_expr(e: &Expr, ctx: &ExprCtx, spec: &Spec) -> String {
    emit_bool_expr_inner(e, ctx, None, false, spec)
}

pub fn emit_perm_bool_expr(e: &Expr, ctx: &ExprCtx, nf_var: &str, spec: &Spec) -> String {
    let scope = PermScope {
        nf_var,
        seq: Cell::new(0),
    };
    emit_bool_expr_inner(e, ctx, Some(&scope), false, spec)
}

fn emit_bool_expr_inner(
    e: &Expr,
    ctx: &ExprCtx,
    perm: Option<&PermScope>,
    in_bool_cmp_field: bool,
    spec: &Spec,
) -> String {
    let can_fail = perm.is_some() && expr_can_fail(e, false);
    match &e.kind {
        ExprKind::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        ExprKind::Ident { name, .. } => {
            if let Some(bv) = ctx.vars.iter().rev().find(|v| v.bspec_name == *name) {
                bv.zig_ident.clone()
            } else {
                zig_struct_field(name)
            }
        }
        ExprKind::Field {
            target,
            field,
            res_idx,
            ..
        } => {
            let base = emit_res_struct_expr_inner(target, ctx, perm, spec);
            let zf = target_zig_field(target, *res_idx, field, ctx, spec);
            let raw = format!("{}.{}", base, zf);
            if in_bool_cmp_field {
                raw
            } else {
                wrap_perm_atomic(perm, can_fail, raw)
            }
        }
        ExprKind::InGroup {
            actor,
            group_name,
            ..
        } => {
            let raw = format!(
                "self.checkGroup({}, {}, {}, .{}, {})",
                emit_str_id_expr_inner(actor, ctx, perm, spec),
                ctx.caller_actor_expr,
                ctx.caller_is_system_expr,
                group_enum_member(spec, group_name),
                ctx.jwt_groups_expr
            );
            wrap_perm_atomic(perm, can_fail, raw)
        }
        ExprKind::RelCall {
            name,
            arg0,
            arg1,
            ..
        } => {
            let rsn = rel_fn_slug(spec, name);
            let a0 = emit_str_id_expr_inner(arg0, ctx, perm, spec);
            let a1 = emit_str_id_expr_inner(arg1, ctx, perm, spec);
            let raw = if ctx.use_zig_try {
                format!(
                    "(try self.checkRel_{}(arena, {}, {}, {}))",
                    rsn, ctx.tx_conn_expr, a0, a1
                )
            } else if let Some(ev) = ctx.eval_err_var {
                if let Some(ps) = perm {
                    let rid = ps.next_id();
                    let nf = ps.nf_var;
                    format!(
                        "(blk_rel_{rid}: {{ const __ra0_{rid} = {a0}; const __ra1_{rid} = {a1}; if ({nf}) break :blk_rel_{rid} false; break :blk_rel_{rid} self.checkRel_{rsn}(arena, {}, __ra0_{rid}, __ra1_{rid}) catch {{ if ({ev} == null) {ev} = TxFail.Db; break :blk_rel_{rid} false; }}; }})",
                        ctx.tx_conn_expr
                    )
                } else {
                    format!(
                        "(self.checkRel_{}(arena, {}, {}, {}) catch blk_rel: {{ if ({} == null) {} = TxFail.Db; break :blk_rel false; }})",
                        rsn, ctx.tx_conn_expr, a0, a1, ev, ev
                    )
                }
            } else {
                format!(
                    "(self.checkRel_{}(arena, {}, {}, {}) catch false)",
                    rsn, ctx.tx_conn_expr, a0, a1
                )
            };
            wrap_perm_atomic(perm, can_fail, raw)
        }
        ExprKind::Unary {
            op: UnaryOp::Not,
            operand,
        } => format!("!({})", emit_bool_expr_inner(operand, ctx, perm, false, spec)),
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And => format!(
                "(({}) and ({}))",
                emit_bool_expr_inner(lhs, ctx, perm, false, spec),
                emit_bool_expr_inner(rhs, ctx, perm, false, spec)
            ),
            BinaryOp::Or => format!(
                "(({}) or ({}))",
                emit_bool_expr_inner(lhs, ctx, perm, false, spec),
                emit_bool_expr_inner(rhs, ctx, perm, false, spec)
            ),
            BinaryOp::Implies => format!(
                "(!({}) or ({}))",
                emit_bool_expr_inner(lhs, ctx, perm, false, spec),
                emit_bool_expr_inner(rhs, ctx, perm, false, spec)
            ),
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let l = emit_int128_expr_inner(lhs, ctx, perm, spec);
                let r = emit_int128_expr_inner(rhs, ctx, perm, spec);
                let sym = match op {
                    BinaryOp::Lt => "<",
                    BinaryOp::Le => "<=",
                    BinaryOp::Gt => ">",
                    BinaryOp::Ge => ">=",
                    _ => unreachable!(),
                };
                wrap_perm_atomic(perm, can_fail, format!("({} {} {})", l, sym, r))
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                let lty = infer_expr_type(lhs, ctx.vars, spec);
                let rty = infer_expr_type(rhs, ctx.vars, spec);
                let ty = if lty != ValueType::Unknown { lty } else { rty };
                let is_eq = *op == BinaryOp::Eq;
                let raw = match ty {
                    ValueType::Int => {
                        let l = emit_int128_expr_inner(lhs, ctx, perm, spec);
                        let r = emit_int128_expr_inner(rhs, ctx, perm, spec);
                        if is_eq {
                            format!("({} == {})", l, r)
                        } else {
                            format!("({} != {})", l, r)
                        }
                    }
                    ValueType::Bool => {
                        let lhs_is_field = matches!(lhs.kind, ExprKind::Field { .. });
                        let rhs_is_field = matches!(rhs.kind, ExprKind::Field { .. });
                        let l = emit_bool_expr_inner(lhs, ctx, perm, lhs_is_field, spec);
                        let r = emit_bool_expr_inner(rhs, ctx, perm, rhs_is_field, spec);
                        if is_eq {
                            format!("({} == {})", l, r)
                        } else {
                            format!("({} != {})", l, r)
                        }
                    }
                    ValueType::State { .. } => {
                        let l = emit_state_expr_inner(lhs, ctx, perm, spec);
                        let r = emit_state_expr_inner(rhs, ctx, perm, spec);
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
                        let l = emit_str_id_expr_inner(lhs, ctx, perm, spec);
                        let r = emit_str_id_expr_inner(rhs, ctx, perm, spec);
                        let caller_vs_sys = (is_caller_actor_var(lhs, ctx) && is_system_lit(rhs))
                            || (is_caller_actor_var(rhs, ctx) && is_system_lit(lhs));
                        if caller_vs_sys {
                            if is_eq {
                                format!(
                                    "({} and std.mem.eql(u8, {}, {}))",
                                    ctx.caller_is_system_expr, l, r
                                )
                            } else {
                                format!(
                                    "(!{} or !std.mem.eql(u8, {}, {}))",
                                    ctx.caller_is_system_expr, l, r
                                )
                            }
                        } else if is_eq {
                            format!("std.mem.eql(u8, {}, {})", l, r)
                        } else {
                            format!("!std.mem.eql(u8, {}, {})", l, r)
                        }
                    }
                };
                wrap_perm_atomic(perm, can_fail, raw)
            }
            _ => "false".to_string(),
        },
        ExprKind::Quant { .. } => {
            let raw = emit_quant_sql_call_inner(e, ctx, perm, spec);
            wrap_perm_atomic(perm, can_fail, raw)
        }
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

struct SqlBuilder<'a, 'b, 'p> {
    ctx: &'a ExprCtx<'b>,
    perm: Option<&'p PermScope<'p>>,
    spec: &'a Spec,
    qvars: Vec<QuantAlias>,
    params: Vec<String>,
    next_alias: usize,
}

impl<'a, 'b, 'p> SqlBuilder<'a, 'b, 'p> {
    fn add_param(&mut self, zig_str_expr: String) -> String {
        self.params.push(zig_str_expr);
        format!("${}", self.params.len())
    }

    fn find_qvar(&self, name: &str) -> Option<QuantAlias> {
        self.qvars.iter().rev().find(|q| q.bspec_var == name).cloned()
    }

    fn resolve_sql_target_res(&self, target: &Expr, res_idx: Option<usize>) -> Option<&'a ResourceDecl> {
        res_idx
            .and_then(|ri| self.spec.resources.get(ri))
            .or_else(|| match self.infer_sql_expr_type(target) {
                ValueType::Resource { name, .. } => {
                    self.spec.resources.iter().find(|r| r.name == name)
                }
                _ => None,
            })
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
                        name: qa.res_name,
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
                if let Some(r) = self.resolve_sql_target_res(target, *res_idx) {
                    if field == "state" && !r.states.is_empty() {
                        if let Some(ri) = self.spec.resources.iter().position(|x| x.name == r.name)
                        {
                            return ValueType::State { res_idx: ri };
                        }
                    }
                    if let Some(f) = r.fields.iter().find(|f| f.name == *field) {
                        return f.ty.clone();
                    }
                }
                if field == "id" {
                    return ValueType::Key;
                }
                if field == "version" {
                    return ValueType::Int;
                }
                ValueType::Unknown
            }
            ExprKind::Unary {
                op: UnaryOp::Neg, ..
            } => ValueType::Int,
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
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr_uses_qvar(lhs) || self.expr_uses_qvar(rhs)
            }
            ExprKind::InGroup { actor, .. } => self.expr_uses_qvar(actor),
            ExprKind::RelCall { arg0, arg1, .. } => {
                self.expr_uses_qvar(arg0) || self.expr_uses_qvar(arg1)
            }
            ExprKind::Quant { .. } => true,
            _ => false,
        }
    }

    /// Emits direct column access (`"_q0"."val"`) or scalar subquery chains
    /// (`(SELECT "_r1"."val" FROM "b" "_r1" WHERE "_r1"."id" = "_q0"."b")`) for `ref` fields of arbitrary depth.
    fn emit_sql_field_access(
        &mut self,
        target: &Expr,
        field: &str,
        res_idx: Option<usize>,
        cast_numeric: bool,
    ) -> Option<String> {
        let r_opt = self.resolve_sql_target_res(target, res_idx);
        let col_zig_q = if let Some(r) = r_opt {
            if r.fields.iter().any(|f| f.name == field) || (!r.states.is_empty() && field == "state") {
                res_col_zig_quote(r, field)
            } else {
                format!("\\\"{}\\\"", sql_raw_ident(field))
            }
        } else {
            format!("\\\"{}\\\"", sql_raw_ident(field))
        };

        if let ExprKind::Ident { name, .. } = &target.kind {
            if let Some(qa) = self.find_qvar(name) {
                return Some(if cast_numeric {
                    format!("(\\\"{}\\\".{}::numeric)", qa.sql_alias, col_zig_q)
                } else {
                    format!("\\\"{}\\\".{}", qa.sql_alias, col_zig_q)
                });
            }
        }

        let r = r_opt?;
        let fk_sql = self.emit_sql_text(target);
        let ref_alias = format!("_r{}", self.next_alias);
        self.next_alias += 1;
        let tbl_zig_q = res_sql_zig_quote(self.spec, &r.name);
        let sel = if cast_numeric {
            format!("\\\"{}\\\".{}::numeric", ref_alias, col_zig_q)
        } else {
            format!("\\\"{}\\\".{}", ref_alias, col_zig_q)
        };
        Some(format!(
            "(SELECT {} FROM {} \\\"{}\\\" WHERE \\\"{}\\\".\\\"id\\\" = {})",
            sel, tbl_zig_q, ref_alias, ref_alias, fk_sql
        ))
    }

    fn emit_sql_num(&mut self, e: &Expr) -> String {
        if !self.expr_uses_qvar(e) {
            match &e.kind {
                ExprKind::IntLit(n) => return format!("({}::numeric)", n),
                _ => {
                    let i128_s = emit_int128_expr_inner(e, self.ctx, self.perm, self.spec);
                    let p = self.add_param(format!("fmtInt128(arena, {})", i128_s));
                    return format!("({}::numeric)", p);
                }
            }
        }
        match &e.kind {
            ExprKind::IntLit(n) => format!("({}::numeric)", n),
            ExprKind::Field {
                target,
                field,
                res_idx,
                ..
            } => self
                .emit_sql_field_access(target, field, *res_idx, true)
                .unwrap_or_else(|| "0::numeric".to_string()),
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
            let zig_s = emit_str_id_expr_inner(e, self.ctx, self.perm, self.spec);
            return self.add_param(zig_s);
        }
        match &e.kind {
            ExprKind::Ident { name, .. } => {
                if let Some(qa) = self.find_qvar(name) {
                    return format!("\\\"{}\\\".\\\"id\\\"", qa.sql_alias);
                }
                "''".to_string()
            }
            ExprKind::Field {
                target,
                field,
                res_idx,
                ..
            } => self
                .emit_sql_field_access(target, field, *res_idx, false)
                .unwrap_or_else(|| "''".to_string()),
            _ => "''".to_string(),
        }
    }

    fn emit_sql_bool(&mut self, e: &Expr) -> String {
        if !self.expr_uses_qvar(e) && !matches!(e.kind, ExprKind::Quant { .. }) {
            let zb = emit_bool_expr_inner(e, self.ctx, self.perm, false, self.spec);
            let p = self.add_param(format!("fmtBool({})", zb));
            return format!("({}::boolean)", p);
        }
        match &e.kind {
            ExprKind::BoolLit(b) => if *b { "TRUE" } else { "FALSE" }.to_string(),
            ExprKind::Field {
                target,
                field,
                res_idx,
                ..
            } => self
                .emit_sql_field_access(target, field, *res_idx, false)
                .unwrap_or_else(|| "FALSE".to_string()),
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
                let gidx_opt = group_idx
                    .or_else(|| self.spec.groups.iter().position(|g| g.name == *group_name));
                let mut parts = Vec::new();
                if let Some(want_gi) = gidx_opt {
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
                let caller_in_grp = format!(
                    "self.checkGroup({}, {}, {}, .{}, {})",
                    self.ctx.caller_actor_expr,
                    self.ctx.caller_actor_expr,
                    self.ctx.caller_is_system_expr,
                    group_enum_member(self.spec, group_name),
                    self.ctx.jwt_groups_expr
                );
                let p_in = self.add_param(format!("fmtBool({})", caller_in_grp));
                let p_act = self.add_param(self.ctx.caller_actor_expr.to_string());
                parts.push(format!(
                    "(({}::boolean) AND {} <> '' AND {} = {})",
                    p_in, p_act, actor_col, p_act
                ));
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
                let rel_tbl_raw = cap_pg_ident(&format!("rel_{}", rel_fn_slug(self.spec, name)));
                let rel_tbl = format!("\\\"{}\\\"", rel_tbl_raw);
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
                            if let ExprKind::Ident {
                                state_val_idx: Some(si),
                                ..
                            } = &rhs.kind
                            {
                                if !is_state_lit(lhs) {
                                    let col = self.emit_sql_text(lhs);
                                    let matches: Vec<String> = matching_state_indices(res, *si)
                                        .into_iter()
                                        .map(|idx| {
                                            format!("'{}'", res.states[idx].replace('\'', "''"))
                                        })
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
                                        .map(|idx| {
                                            format!("'{}'", res.states[idx].replace('\'', "''"))
                                        })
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
        let tbl = res_sql_zig_quote(self.spec, res_name);
        self.qvars.push(QuantAlias {
            bspec_var: var_name.to_string(),
            res_name: res_name.to_string(),
            sql_alias: alias.clone(),
        });
        let cond_sql = self.emit_sql_bool(body);
        self.qvars.pop();
        if is_forall {
            format!(
                "NOT EXISTS (SELECT 1 FROM {} \\\"{}\\\" WHERE ({}) IS NOT TRUE)",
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

fn emit_quant_sql_call_inner(
    e: &Expr,
    ctx: &ExprCtx,
    perm: Option<&PermScope>,
    spec: &Spec,
) -> String {
    let mut builder = SqlBuilder {
        ctx,
        perm,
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
    if ctx.use_zig_try {
        format!(
            "(try self.evalSqlBool(arena, {}, \"{}\", {}))",
            ctx.tx_conn_expr, sql, params_str
        )
    } else if let Some(ev) = ctx.eval_err_var {
        if let Some(ps) = perm {
            let sid = ps.next_id();
            let nf = ps.nf_var;
            format!(
                "(blk_sql_{sid}: {{ const __sp_{sid}: []const ?[]const u8 = {params_str}; if ({nf}) break :blk_sql_{sid} false; break :blk_sql_{sid} self.evalSqlBool(arena, {}, \"{sql}\", __sp_{sid}) catch {{ if ({ev} == null) {ev} = TxFail.Db; break :blk_sql_{sid} false; }}; }})",
                ctx.tx_conn_expr
            )
        } else {
            format!(
                "(self.evalSqlBool(arena, {}, \"{}\", {}) catch blk_sql: {{ if ({} == null) {} = TxFail.Db; break :blk_sql false; }})",
                ctx.tx_conn_expr, sql, params_str, ev, ev
            )
        }
    } else {
        format!(
            "(self.evalSqlBool(arena, {}, \"{}\", {}) catch false)",
            ctx.tx_conn_expr, sql, params_str
        )
    }
}
