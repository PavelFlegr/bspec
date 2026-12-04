use super::db_ops::*;
use std::collections::{BTreeMap, HashSet};

use crate::ast::*;

use super::expr::*;
use super::naming::*;

pub enum FlowMode<'a> {
    Action {
        act: &'a ActionDecl,
        ap: &'a str,
        ret_ty: Option<&'a ValueType>,
        branches: &'a [Branch],
        in_comp: bool,
    },
    Event,
}

pub struct StmtGen<'a> {
    pub spec: &'a Spec,
    pub has_db_rules: bool,
    pub next_id: usize,
}

#[derive(Clone)]
pub struct ActiveTx {
    pub blk_label: String,
    pub touched_res_idxs: Vec<usize>,
}

impl<'a> StmtGen<'a> {
    pub fn fresh_id(&mut self) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        id
    }
}

/* ==================== 1. Transitive Effect & Parallel Batch Analyzer ==================== */

pub struct CalleeEffects {
    pub reads: HashSet<String>,
    pub writes: HashSet<String>,
}

pub fn collect_callee_effects(spec: &Spec, callee_name: &str) -> CalleeEffects {
    let mut eff = CalleeEffects {
        reads: HashSet::new(),
        writes: HashSet::new(),
    };
    let mut visited = HashSet::new();
    collect_callee_effects_rec(spec, callee_name, &mut visited, &mut eff);
    eff
}

fn collect_callee_effects_rec(
    spec: &Spec,
    callee_name: &str,
    visited: &mut HashSet<String>,
    eff: &mut CalleeEffects,
) {
    if !visited.insert(callee_name.to_string()) {
        return;
    }
    let Some(act) = spec.actions.iter().find(|a| a.name == callee_name) else {
        return;
    };
    let mut base_vars: Vec<(String, String)> = act
        .params
        .iter()
        .filter_map(|p| {
            if let ValueType::Resource { name, .. } = &p.ty {
                Some((p._name.clone(), name.clone()))
            } else {
                None
            }
        })
        .collect();

    let mut body_callees = HashSet::new();
    for br in &act.branches {
        collect_body_callees(&br.body, &mut body_callees);
        let mut local_vars = base_vars.clone();
        scan_stmt_effects(spec, &br.body, &mut local_vars, visited, eff);
    }
    for hc in &act.calls {
        if !body_callees.contains(hc) {
            collect_callee_effects_rec(spec, hc, visited, eff);
        }
    }
    let _ = &mut base_vars;
}

fn scan_stmt_effects(
    spec: &Spec,
    stmts: &[Stmt],
    var_res: &mut Vec<(String, String)>,
    visited: &mut HashSet<String>,
    eff: &mut CalleeEffects,
) {
    for st in stmts {
        match &st.kind {
            StmtKind::Assign { target_name, .. } => {
                if let Some((_, rname)) = var_res.iter().rev().find(|(p, _)| p == target_name) {
                    eff.writes.insert(rname.clone());
                } else {
                    eff.writes.insert(target_name.clone());
                }
            }
            StmtKind::Delete {
                target_name,
                by_key,
            } => {
                if by_key.is_some() {
                    eff.writes.insert(target_name.clone());
                } else if let Some((_, rname)) = var_res.iter().rev().find(|(p, _)| p == target_name) {
                    eff.writes.insert(rname.clone());
                } else {
                    eff.writes.insert(target_name.clone());
                }
            }
            StmtKind::Create {
                var_name, res_name, ..
            }
            | StmtKind::Upsert {
                var_name, res_name, ..
            } => {
                eff.writes.insert(res_name.clone());
                if let Some(vn) = var_name {
                    var_res.push((vn.clone(), res_name.clone()));
                }
            }
            StmtKind::Query {
                var_name, res_name, ..
            } => {
                eff.reads.insert(res_name.clone());
                if let Some(vn) = var_name {
                    var_res.push((vn.clone(), res_name.clone()));
                }
            }
            StmtKind::ForQuery {
                var_name,
                res_name,
                body,
                ..
            } => {
                eff.reads.insert(res_name.clone());
                let saved = var_res.len();
                var_res.push((var_name.clone(), res_name.clone()));
                scan_stmt_effects(spec, body, var_res, visited, eff);
                var_res.truncate(saved);
            }
            StmtKind::Tx { locks, body, .. } => {
                for l in locks {
                    if let Some((_, rname)) = var_res.iter().rev().find(|(p, _)| p == l) {
                        eff.writes.insert(rname.clone());
                    } else if spec.resources.iter().any(|r| r.name == *l) {
                        eff.writes.insert(l.clone());
                    }
                }
                scan_stmt_effects(spec, body, var_res, visited, eff);
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                let saved = var_res.len();
                scan_stmt_effects(spec, then_body, var_res, visited, eff);
                var_res.truncate(saved);
                scan_stmt_effects(spec, else_body, var_res, visited, eff);
                var_res.truncate(saved);
            }
            StmtKind::Call { callee, .. } => {
                collect_callee_effects_rec(spec, callee, visited, eff);
            }
            StmtKind::LetCall {
                var_name, callee, ..
            } => {
                collect_callee_effects_rec(spec, callee, visited, eff);
                if let Some(ca) = spec.actions.iter().find(|a| a.name == *callee) {
                    if let Some(ValueType::Resource { name, .. }) = &ca.return_type {
                        var_res.push((var_name.clone(), name.clone()));
                    }
                }
            }
            StmtKind::Spawn { .. } => {
                eff.writes.insert("__outbox__".to_string());
            }
            StmtKind::Assume { .. } | StmtKind::Return { .. } => {}
        }
    }
}

fn expr_uses_any(e: &Expr, names: &HashSet<String>) -> bool {
    match &e.kind {
        ExprKind::Ident { name, .. } => names.contains(name),
        ExprKind::Field { target, .. } => expr_uses_any(target, names),
        ExprKind::Unary { operand, .. } => expr_uses_any(operand, names),
        ExprKind::Binary { lhs, rhs, .. } => expr_uses_any(lhs, names) || expr_uses_any(rhs, names),
        ExprKind::InGroup { actor, .. } => expr_uses_any(actor, names),
        ExprKind::RelCall { arg0, arg1, .. } => {
            expr_uses_any(arg0, names) || expr_uses_any(arg1, names)
        }
        ExprKind::Quant { body, .. } => expr_uses_any(body, names),
        _ => false,
    }
}

pub fn parallel_call_batch_len(spec: &Spec, stmts: &[Stmt], start: usize) -> usize {
    let mut bound_vars: HashSet<String> = HashSet::new();
    let mut batch_reads: HashSet<String> = HashSet::new();
    let mut batch_writes: HashSet<String> = HashSet::new();
    let mut has_required_call = false;
    let mut count = 0;

    for st in &stmts[start..] {
        // Never add another call after a non-best_effort call, because if the required call fails
        // the subsequent call must NOT have executed!
        if has_required_call {
            break;
        }
        let (var_opt, callee, args, is_be) = match &st.kind {
            StmtKind::Call {
                callee,
                args,
                best_effort,
                ..
            } => {
                let ca = spec.actions.iter().find(|a| a.name == *callee);
                let be = *best_effort || ca.is_some_and(|a| a.best_effort);
                (None, callee.as_str(), args.as_slice(), be)
            }
            StmtKind::LetCall {
                var_name,
                callee,
                args,
                best_effort,
                ..
            } => {
                let ca = spec.actions.iter().find(|a| a.name == *callee);
                let be = *best_effort || ca.is_some_and(|a| a.best_effort);
                (Some(var_name.as_str()), callee.as_str(), args.as_slice(), be)
            }
            _ => break,
        };
        if args.iter().any(|a| expr_uses_any(a, &bound_vars)) {
            break;
        }
        let eff = collect_callee_effects(spec, callee);
        let conflicts = eff
            .writes
            .iter()
            .any(|w| batch_writes.contains(w) || batch_reads.contains(w))
            || eff.reads.iter().any(|r| batch_writes.contains(r));
        if conflicts {
            break;
        }
        if let Some(v) = var_opt {
            bound_vars.insert(v.to_string());
        }
        batch_reads.extend(eff.reads);
        batch_writes.extend(eff.writes);
        if !is_be {
            has_required_call = true;
        }
        count += 1;
    }

    if count >= 2 { count } else { 0 }
}

/* ==================== 2. AST Helpers for Header Calls/Spawns & Tx Hoisting ==================== */

pub fn collect_body_callees(stmts: &[Stmt], out: &mut HashSet<String>) {
    for st in stmts {
        match &st.kind {
            StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                out.insert(callee.clone());
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                collect_body_callees(then_body, out);
                collect_body_callees(else_body, out);
            }
            StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => {
                collect_body_callees(body, out);
            }
            _ => {}
        }
    }
}

pub fn collect_body_spawns(stmts: &[Stmt], out: &mut HashSet<String>) {
    for st in stmts {
        match &st.kind {
            StmtKind::Spawn { event_name, .. } => {
                out.insert(event_name.clone());
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                collect_body_spawns(then_body, out);
                collect_body_spawns(else_body, out);
            }
            StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => {
                collect_body_spawns(body, out);
            }
            _ => {}
        }
    }
}

fn collect_tx_touched_resources(
    spec: &Spec,
    stmts: &[Stmt],
    vars: &mut Vec<BoundVar>,
    touched: &mut BTreeMap<usize, ()>,
) {
    for st in stmts {
        match &st.kind {
            StmtKind::Assign { target_name, .. } => {
                if let Some(bv) = vars.iter().rev().find(|v| v.bspec_name == *target_name) {
                    if let ValueType::Resource { name, .. } = &bv.ty {
                        if let Some(ri) = spec.resources.iter().position(|r| r.name == *name) {
                            touched.insert(ri, ());
                        }
                    }
                }
            }
            StmtKind::Create {
                var_name, res_name, ..
            }
            | StmtKind::Upsert {
                var_name, res_name, ..
            } => {
                let ri_opt = spec.resources.iter().position(|r| r.name == *res_name);
                if let Some(ri) = ri_opt {
                    touched.insert(ri, ());
                }
                if let Some(vn) = var_name {
                    vars.push(BoundVar {
                        bspec_name: vn.clone(),
                        zig_ident: String::new(),
                        ty: ValueType::Resource {
                            name: res_name.clone(),
                            res_idx: ri_opt,
                        },
                        is_ptr: false,
                    });
                }
            }
            StmtKind::Query {
                var_name, res_name, ..
            } => {
                if let Some(vn) = var_name {
                    let ri_opt = spec.resources.iter().position(|r| r.name == *res_name);
                    vars.push(BoundVar {
                        bspec_name: vn.clone(),
                        zig_ident: String::new(),
                        ty: ValueType::Resource {
                            name: res_name.clone(),
                            res_idx: ri_opt,
                        },
                        is_ptr: false,
                    });
                }
            }
            StmtKind::LetCall {
                var_name, callee, ..
            } => {
                let ty = spec
                    .actions
                    .iter()
                    .find(|a| a.name == *callee)
                    .and_then(|a| a.return_type.clone())
                    .unwrap_or(ValueType::Int);
                vars.push(BoundVar {
                    bspec_name: var_name.clone(),
                    zig_ident: String::new(),
                    ty,
                    is_ptr: false,
                });
            }
            StmtKind::Delete {
                target_name,
                by_key,
            } => {
                if by_key.is_some() {
                    if let Some(ri) = spec.resources.iter().position(|r| r.name == *target_name) {
                        touched.insert(ri, ());
                    }
                } else if let Some(bv) = vars.iter().rev().find(|v| v.bspec_name == *target_name) {
                    if let ValueType::Resource { name, .. } = &bv.ty {
                        if let Some(ri) = spec.resources.iter().position(|r| r.name == *name) {
                            touched.insert(ri, ());
                        }
                    }
                }
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                let saved = vars.len();
                collect_tx_touched_resources(spec, then_body, vars, touched);
                vars.truncate(saved);
                collect_tx_touched_resources(spec, else_body, vars, touched);
                vars.truncate(saved);
            }
            StmtKind::Tx { body, .. } => {
                collect_tx_touched_resources(spec, body, vars, touched);
            }
            StmtKind::ForQuery {
                var_name,
                res_name,
                body,
                ..
            } => {
                let ri_opt = spec.resources.iter().position(|r| r.name == *res_name);
                if let Some(ri) = ri_opt {
                    touched.insert(ri, ());
                }
                let saved = vars.len();
                vars.push(BoundVar {
                    bspec_name: var_name.clone(),
                    zig_ident: String::new(),
                    ty: ValueType::Resource {
                        name: res_name.clone(),
                        res_idx: ri_opt,
                    },
                    is_ptr: true,
                });
                collect_tx_touched_resources(spec, body, vars, touched);
                vars.truncate(saved);
            }
            _ => {}
        }
    }
}

/// Hoists `let` bindings introduced directly inside a `tx` (or nested `tx`) to the enclosing Zig scope
/// so they remain visible after the `tx` commits (matching `sema.rs:1667`).
fn hoist_tx_let_bindings(
    gen: &mut StmtGen,
    stmts: &[Stmt],
    hoisted: &mut BTreeMap<usize, String>,
    vars: &mut Vec<BoundVar>,
    ind: &str,
    out: &mut String,
) {
    for st in stmts {
        let key = st as *const Stmt as usize;
        match &st.kind {
            StmtKind::Create {
                var_name: Some(vn),
                res_name,
                ..
            }
            | StmtKind::Upsert {
                var_name: Some(vn),
                res_name,
                ..
            }
            | StmtKind::Query {
                var_name: Some(vn),
                res_name,
                ..
            } => {
                let id = gen.fresh_id();
                let zname = format!("v_{}_{}", id, to_snake_raw(vn));
                let rp = res_type_ident(gen.spec, res_name);
                out.push_str(&format!(
                    "{}var {}: {} = .{{}};\n{}_ = .{{ &{} }};\n",
                    ind, zname, rp, ind, zname
                ));
                hoisted.insert(key, zname.clone());
                vars.push(BoundVar {
                    bspec_name: vn.clone(),
                    zig_ident: zname,
                    ty: ValueType::Resource {
                        name: res_name.clone(),
                        res_idx: gen.spec.resources.iter().position(|r| r.name == *res_name),
                    },
                    is_ptr: false,
                });
            }
            StmtKind::LetCall {
                var_name, callee, ..
            } => {
                let id = gen.fresh_id();
                let zname = format!("v_{}_{}", id, to_snake_raw(var_name));
                let c_ret = gen
                    .spec
                    .actions
                    .iter()
                    .find(|a| a.name == *callee)
                    .and_then(|a| a.return_type.clone())
                    .unwrap_or(ValueType::Int);
                let zty = zig_value_type(gen.spec, &c_ret, true);
                let zero = zig_zero_expr(gen.spec, &c_ret, true);
                out.push_str(&format!(
                    "{}var {}: {} = {};\n{}_ = .{{ &{} }};\n",
                    ind, zname, zty, zero, ind, zname
                ));
                hoisted.insert(key, zname.clone());
                vars.push(BoundVar {
                    bspec_name: var_name.clone(),
                    zig_ident: zname,
                    ty: c_ret,
                    is_ptr: false,
                });
            }
            StmtKind::Tx { body, .. } => {
                hoist_tx_let_bindings(gen, body, hoisted, vars, ind, out);
            }
            _ => {}
        }
    }
}

/* ==================== 3. Action & Event Emitters ==================== */

pub(super) fn emit_break_outcome(mode: &FlowMode, cat: &str) -> String {
    match mode {
        FlowMode::Action { .. } => format!("break :__body_blk .{{ .outcome = .{} }}", zig_enum_member(cat)),
        FlowMode::Event => {
            let ok = matches!(cat, "Ok" | "InvalidState");
            format!("break :__body_blk {}", if ok { "true" } else { "false" })
        }
    }
}

fn assume_fail_cat(mode: &FlowMode) -> &'static str {
    match mode {
        FlowMode::Action { branches, .. } => {
            let has_invalid = branches
                .iter()
                .any(|b| matches!(b.category, ErrorCategory::InvalidState));
            let has_rule = branches
                .iter()
                .any(|b| matches!(b.category, ErrorCategory::RuleViolation));
            if has_invalid || !has_rule {
                "InvalidState"
            } else {
                "RuleViolation"
            }
        }
        FlowMode::Event { .. } => "InvalidState",
    }
}

fn emit_lock_key_expr(
    lock_spec: &str,
    vars: &[BoundVar],
    scope_prefix: &str,
    spec: &Spec,
) -> String {
    if let Some(bv) = vars.iter().find(|v| v.bspec_name == lock_spec) {
        let ctx = ExprCtx {
            vars,
            tx_conn_expr: "null",
            caller_actor_expr: "\"\"",
            jwt_groups_expr: "&.{}",
            ov_var: None,
        };
        let fake_expr = Expr {
            loc: SrcLoc {
                line: 0,
                col: 0,
                file: 0,
            },
            kind: ExprKind::Ident {
                name: bv.bspec_name.clone(),
                state_res_idx: None,
                state_val_idx: None,
                system_idx: None,
            },
            ty: bv.ty.clone(),
            origin_layer: 0,
        };
        let val_s = emit_str_id_expr(&fake_expr, &ctx, spec);
        format!(
            "(std.fmt.allocPrint(arena, \"{}:{{s}}\", .{{ {} }}) catch {})",
            scope_prefix.replace('"', "\\\""),
            val_s,
            zig_str_lit(lock_spec)
        )
    } else {
        zig_str_lit(lock_spec)
    }
}

pub fn emit_zig_action(spec: &Spec, has_db_rules: bool, act: &ActionDecl, out: &mut String) {
    let ap = act_type_prefix(spec, &act.name);
    let asn = fn_slug(&act.name);
    let mut gen = StmtGen {
        spec,
        has_db_rules,
        next_id: 0,
    };

    let mut params_sig = vec![
        "self: *Runtime".to_string(),
        "arena: Allocator".to_string(),
        "tc: *const TraceCtx".to_string(),
        "actor: []const u8".to_string(),
        "jwt_groups: []const Group".to_string(),
        "idemp_key: ?[]const u8".to_string(),
    ];
    let mut raw_params: Vec<(String, String, ValueType)> = Vec::new();
    for (pi, p) in act.params.iter().enumerate() {
        let raw_pn = format!("raw_p_{}_{}", pi, to_snake_raw(&p._name));
        let is_mut = matches!(p.ty, ValueType::Resource { .. });
        params_sig.push(format!("{}: {}", raw_pn, zig_param_type(spec, &p.ty, is_mut)));
        raw_params.push((p._name.clone(), raw_pn, p.ty.clone()));
    }

    out.push_str(&format!(
        "    pub fn action_{}({}) {}Result {{\n",
        asn,
        params_sig.join(", "),
        ap
    ));

    // Sync aliased Resource pointers (`a.id == b.id` -> `p_b = p_a`) so mutations/reloads stay coherent!
    let mut var_types: Vec<BoundVar> = Vec::new();
    let mut discard_items = vec![
        "&self".to_string(),
        "arena".to_string(),
        "tc".to_string(),
        "actor".to_string(),
        "jwt_groups".to_string(),
        "idemp_key".to_string(),
    ];
    for (pi, (bname, raw_pn, ty)) in raw_params.iter().enumerate() {
        discard_items.push(raw_pn.clone());
        let pn = format!("p_{}_{}", pi, to_snake_raw(bname));
        if let ValueType::Resource { name: rname, .. } = ty {
            let rp = res_type_ident(spec, rname);
            let earlier: Vec<&BoundVar> = var_types
                .iter()
                .filter(|v| matches!(&v.ty, ValueType::Resource { name, .. } if name == rname))
                .collect();
            if earlier.is_empty() {
                out.push_str(&format!("        const {}: *{} = {};\n", pn, rp, raw_pn));
            } else {
                let mut expr_s = raw_pn.clone();
                for ev in earlier.into_iter().rev() {
                    expr_s = format!(
                        "if (std.mem.eql(u8, {}.id, {}.id)) {} else {}",
                        raw_pn, ev.zig_ident, ev.zig_ident, expr_s
                    );
                }
                out.push_str(&format!("        const {}: *{} = {};\n", pn, rp, expr_s));
            }
            discard_items.push(pn.clone());
            var_types.push(BoundVar {
                bspec_name: bname.clone(),
                zig_ident: pn,
                ty: ty.clone(),
                is_ptr: true,
            });
        } else {
            out.push_str(&format!(
                "        const {}: {} = {};\n",
                pn,
                zig_param_type(spec, ty, false),
                raw_pn
            ));
            discard_items.push(pn.clone());
            var_types.push(BoundVar {
                bspec_name: bname.clone(),
                zig_ident: pn,
                ty: ty.clone(),
                is_ptr: false,
            });
        }
    }
    out.push_str(&format!("        _ = .{{ {} }};\n", discard_items.join(", ")));

    // 1. Enforce ALL permissions declared on this action (`p1 or p2 or ...`) regardless of `on Unauthorized` branch!
    let perms: Vec<&PermissionDecl> = spec
        .permissions
        .iter()
        .filter(|p| p.action_name == act.name)
        .collect();
    if !perms.is_empty() {
        out.push_str("        {\n            var __auth_ok: bool = false;\n");
        for (pi, perm) in perms.iter().enumerate() {
            let mut perm_vars: Vec<BoundVar> = Vec::new();
            let has_actor_first = perm.param_names.len() == act.params.len() + 1;
            if has_actor_first {
                perm_vars.push(BoundVar {
                    bspec_name: perm.param_names[0].clone(),
                    zig_ident: "actor".to_string(),
                    ty: ValueType::Actor,
                    is_ptr: false,
                });
                for (i, pn) in perm.param_names[1..].iter().enumerate() {
                    if let Some(bv) = var_types.get(i) {
                        perm_vars.push(BoundVar {
                            bspec_name: pn.clone(),
                            zig_ident: bv.zig_ident.clone(),
                            ty: bv.ty.clone(),
                            is_ptr: bv.is_ptr,
                        });
                    }
                }
            } else {
                for (i, pn) in perm.param_names.iter().enumerate() {
                    if let Some(bv) = var_types.get(i) {
                        perm_vars.push(BoundVar {
                            bspec_name: pn.clone(),
                            zig_ident: bv.zig_ident.clone(),
                            ty: bv.ty.clone(),
                            is_ptr: bv.is_ptr,
                        });
                    }
                }
            }
            let ov_name = format!("__perm_ov_{}", pi);
            out.push_str(&format!(
                "            if (!__auth_ok) {{\n                var {}: bool = false;\n                _ = .{{ &{} }};\n",
                ov_name, ov_name
            ));
            let pctx = ExprCtx {
                vars: &perm_vars,
                tx_conn_expr: "null",
                caller_actor_expr: "actor",
                jwt_groups_expr: "jwt_groups",
                ov_var: Some(&ov_name),
            };
            let cond = emit_bool_expr(&perm.body, &pctx, spec);
            out.push_str(&format!(
                "                const __p_cond = {};\n                if (!{} and __p_cond) __auth_ok = true;\n            }}\n",
                cond, ov_name
            ));
        }
        out.push_str("            if (!__auth_ok) return .{ .outcome = .Unauthorized };\n        }\n");
    }

    // 2. Distributed lock (`serialized(...)`) via PostgreSQL session advisory lock
    if let Some(ref dlock) = act.distributed_lock {
        let lk_expr = emit_lock_key_expr(dlock, &var_types, &act.name, spec);
        out.push_str(&format!(
            "        const __lock_key: []const u8 = {};\n\
             \x20       const __adv_conn = self.acquireAdvisoryLock(arena, __lock_key) orelse return .{{ .outcome = .ResourceUnavailable }};\n\
             \x20       defer self.releaseAdvisoryLock(arena, __adv_conn, __lock_key);\n",
            lk_expr
        ));
    }

    // 3. Outcome-aware Idempotency check (`idempotent` / `idempotent by(param)`)
    if act.idempotent {
        let fallback_ik = if let Some(ref ik_param) = act.idempotency_key {
            if let Some(bv) = var_types.iter().find(|v| v.bspec_name == *ik_param) {
                let pctx = ExprCtx {
                    vars: &var_types,
                    tx_conn_expr: "null",
                    caller_actor_expr: "actor",
                    jwt_groups_expr: "jwt_groups",
                    ov_var: None,
                };
                let fake = Expr {
                    loc: SrcLoc {
                        line: 0,
                        col: 0,
                        file: 0,
                    },
                    kind: ExprKind::Ident {
                        name: bv.bspec_name.clone(),
                        state_res_idx: None,
                        state_val_idx: None,
                        system_idx: None,
                    },
                    ty: bv.ty.clone(),
                    origin_layer: 0,
                };
                format!("@as(?[]const u8, {})", emit_str_id_expr(&fake, &pctx, spec))
            } else {
                "@as(?[]const u8, null)".to_string()
            }
        } else {
            "@as(?[]const u8, null)".to_string()
        };
        out.push_str(&format!(
            "        const __eff_ik: ?[]const u8 = if (idemp_key) |ik| (if (ik.len > 0) ik else {}) else {};\n\
             \x20       var __claimed_ik: ?[]const u8 = null;\n\
             \x20       if (__eff_ik) |ik| {{\n\
             \x20           if (ik.len > 0) {{\n\
             \x20               const claimed = self.claimIdempotency(arena, {}, ik) catch return .{{ .outcome = .ResourceUnavailable }};\n\
             \x20               if (!claimed) return .{{ .outcome = .DuplicateRequest }};\n\
             \x20               __claimed_ik = ik;\n\
             \x20           }}\n\
             \x20       }}\n",
            fallback_ik,
            fallback_ik,
            zig_str_lit(&act.name)
        ));
    }

    // 4. Body block (`__body_blk`)
    out.push_str(&format!("        const __act_res: {}Result = __body_blk: {{\n", ap));

    let mode = FlowMode::Action {
        act,
        ap: &ap,
        ret_ty: act.return_type.as_ref(),
        branches: &act.branches,
        in_comp: false,
    };

    let mut all_body_callees = HashSet::new();
    for br in &act.branches {
        collect_body_callees(&br.body, &mut all_body_callees);
    }

    let mut ends_with_return = false;
    if let Some(ok_br) = act
        .branches
        .iter()
        .find(|b| matches!(b.category, ErrorCategory::Ok))
    {
        ends_with_return = matches!(
            ok_br.body.last().map(|s| &s.kind),
            Some(StmtKind::Return { .. })
        );
        emit_zig_stmts(
            &mut gen,
            &mode,
            &ok_br.body,
            &mut var_types,
            None,
            None,
            "            ",
            out,
        );
        if !ends_with_return {
            // Header-only `calls` on action
            for callee in &act.calls {
                if !all_body_callees.contains(callee) {
                    emit_header_call(&mut gen, &mode, callee, &var_types, None, "            ", out);
                }
            }
            // Header-only `spawns` on `on Ok` branch
            let mut ok_body_spawns = HashSet::new();
            collect_body_spawns(&ok_br.body, &mut ok_body_spawns);
            for sp in &ok_br.spawns {
                if !ok_body_spawns.contains(sp) {
                    emit_header_spawn(&mut gen, &mode, sp, &var_types, None, "            ", out);
                }
            }
        }
    } else {
        for callee in &act.calls {
            if !all_body_callees.contains(callee) {
                emit_header_call(&mut gen, &mode, callee, &var_types, None, "            ", out);
            }
        }
    }

    if !ends_with_return {
        if act.return_type.is_none() {
            out.push_str("            break :__body_blk .{ .outcome = .Ok };\n");
        } else {
            out.push_str("            break :__body_blk .{ .outcome = .Ok, .value = null };\n");
        }
    }
    out.push_str("        };\n");

    if act.idempotent {
        out.push_str(&format!(
            "        if (__claimed_ik) |ik| {{\n\
             \x20           if (__act_res.outcome == .ResourceUnavailable or __act_res.outcome == .Timeout) {{\n\
             \x20               self.releaseIdempotency(arena, {}, ik);\n\
             \x20           }} else {{\n\
             \x20               self.completeIdempotency(arena, {}, ik, @tagName(__act_res.outcome));\n\
             \x20           }}\n\
             \x20       }}\n",
            zig_str_lit(&act.name),
            zig_str_lit(&act.name)
        ));
    }

    out.push_str("        return __act_res;\n    }\n\n");
}

pub fn emit_zig_event_handler(spec: &Spec, has_db_rules: bool, ev: &EventDecl, out: &mut String) {
    let esn = fn_slug(&ev.name);
    let mut gen = StmtGen {
        spec,
        has_db_rules,
        next_id: 0,
    };

    out.push_str(&format!(
        "    fn handleEvent_{}(self: *Runtime, arena: Allocator, body: []const u8, incoming_tp: ?[]const u8) bool {{\n\
         \x20       const tc = nextTraceCtx(self.io, incoming_tp);\n\
         \x20       _ = .{{ &self, arena, body, &tc }};\n",
        esn
    ));

    // Parse JSON array payload `[arg0, arg1, ...]`
    if !ev.params.is_empty() {
        out.push_str(
            "        var __ev_items: []const std.json.Value = &.{};\n\
             \x20       if (body.len > 0) {\n\
             \x20           const __parsed = std.json.parseFromSlice(std.json.Value, arena, body, .{}) catch return true;\n\
             \x20           if (__parsed.value != .array) return true;\n\
             \x20           __ev_items = __parsed.value.array.items;\n\
             \x20       }\n",
        );
    }

    let mut var_types: Vec<BoundVar> = Vec::new();
    for (pi, p) in ev.params.iter().enumerate() {
        let pn = format!("p_{}_{}", pi, to_snake_raw(&p._name));
        match &p.ty {
            ValueType::Resource { name: rname, .. } => {
                let rp = res_type_ident(spec, rname);
                let tbl = sql_zig_quote(rname);
                out.push_str(&format!(
                    "        const {}_id: []const u8 = if ({} < __ev_items.len and __ev_items[{}] == .string) __ev_items[{}].string else \"\";\n\
                     \x20       var {}: {} = blk_ev_{}: {{\n\
                     \x20           const __ec = self.pg_pool.acquire() catch return false;\n\
                     \x20           defer self.pg_pool.release(__ec);\n\
                     \x20           const __eqr = __ec.query(arena, \"SELECT * FROM {} WHERE \\\"id\\\" = $1\", &.{{ {}_id }}) catch return false;\n\
                     \x20           if (__eqr.rows.len == 0) return true;\n\
                     \x20           break :blk_ev_{} {}.fromRow(__eqr.rows[0]);\n\
                     \x20       }};\n\
                     \x20       _ = .{{ &{} }};\n",
                    pn, pi, pi, pi, pn, rp, pi, tbl, pn, pi, rp, pn
                ));
                var_types.push(BoundVar {
                    bspec_name: p._name.clone(),
                    zig_ident: pn,
                    ty: p.ty.clone(),
                    is_ptr: false,
                });
            }
            ValueType::Int => {
                out.push_str(&format!(
                    "        const {}: i64 = if ({} < __ev_items.len) switch (__ev_items[{}]) {{ .integer => |v| v, .string => |s| std.fmt.parseInt(i64, s, 10) catch 0, else => 0 }} else 0;\n\
                     \x20       _ = .{{ &{} }};\n",
                    pn, pi, pi, pn
                ));
                var_types.push(BoundVar {
                    bspec_name: p._name.clone(),
                    zig_ident: pn,
                    ty: p.ty.clone(),
                    is_ptr: false,
                });
            }
            ValueType::Bool => {
                out.push_str(&format!(
                    "        const {}: bool = if ({} < __ev_items.len) switch (__ev_items[{}]) {{ .bool => |v| v, .string => |s| std.mem.eql(u8, s, \"true\"), else => false }} else false;\n\
                     \x20       _ = .{{ &{} }};\n",
                    pn, pi, pi, pn
                ));
                var_types.push(BoundVar {
                    bspec_name: p._name.clone(),
                    zig_ident: pn,
                    ty: p.ty.clone(),
                    is_ptr: false,
                });
            }
            ValueType::State { res_idx } => {
                let rp = res_type_ident(spec, &spec.resources[*res_idx].name);
                out.push_str(&format!(
                    "        const {}: {}State = {}State.fromDb(if ({} < __ev_items.len and __ev_items[{}] == .string) __ev_items[{}].string else \"\");\n\
                     \x20       _ = .{{ &{} }};\n",
                    pn, rp, rp, pi, pi, pi, pn
                ));
                var_types.push(BoundVar {
                    bspec_name: p._name.clone(),
                    zig_ident: pn,
                    ty: p.ty.clone(),
                    is_ptr: false,
                });
            }
            _ => {
                out.push_str(&format!(
                    "        const {}: []const u8 = if ({} < __ev_items.len and __ev_items[{}] == .string) __ev_items[{}].string else \"\";\n\
                     \x20       _ = .{{ &{} }};\n",
                    pn, pi, pi, pi, pn
                ));
                var_types.push(BoundVar {
                    bspec_name: p._name.clone(),
                    zig_ident: pn,
                    ty: p.ty.clone(),
                    is_ptr: false,
                });
            }
        }
    }

    // Event distributed lock (`serialized(...)`)
    if let Some(ref dlock) = ev.distributed_lock {
        let lk_expr = emit_lock_key_expr(dlock, &var_types, &format!("event:{}", ev.name), spec);
        out.push_str(&format!(
            "        const __lock_key: []const u8 = {};\n\
             \x20       const __adv_conn = self.acquireAdvisoryLock(arena, __lock_key) orelse return false;\n\
             \x20       defer self.releaseAdvisoryLock(arena, __adv_conn, __lock_key);\n",
            lk_expr
        ));
    }

    // Event idempotency (`idempotent` / `idempotent by(param)`)
    let ev_scope = format!("event:{}", ev.name);
    if ev.idempotent {
        let ik_expr = if let Some(ref ik_param) = ev.idempotency_key {
            if let Some(bv) = var_types.iter().find(|v| v.bspec_name == *ik_param) {
                let pctx = ExprCtx {
                    vars: &var_types,
                    tx_conn_expr: "null",
                    caller_actor_expr: "\"\"",
                    jwt_groups_expr: "&.{}",
                    ov_var: None,
                };
                let fake = Expr {
                    loc: SrcLoc {
                        line: 0,
                        col: 0,
                        file: 0,
                    },
                    kind: ExprKind::Ident {
                        name: bv.bspec_name.clone(),
                        state_res_idx: None,
                        state_val_idx: None,
                        system_idx: None,
                    },
                    ty: bv.ty.clone(),
                    origin_layer: 0,
                };
                emit_str_id_expr(&fake, &pctx, spec)
            } else {
                "hashEventPayload(arena, body)".to_string()
            }
        } else {
            "hashEventPayload(arena, body)".to_string()
        };
        out.push_str(&format!(
            "        const __ev_ik: []const u8 = {};\n\
             \x20       if (__ev_ik.len > 0) {{\n\
             \x20           const claimed = self.claimIdempotency(arena, {}, __ev_ik) catch return false;\n\
             \x20           if (!claimed) return true;\n\
             \x20       }}\n",
            ik_expr,
            zig_str_lit(&ev_scope)
        ));
    }

    out.push_str("        const __ev_ok: bool = __body_blk: {\n");

    let mode = FlowMode::Event;
    let mut all_ev_body_callees = HashSet::new();
    for h in &ev.handlers {
        collect_body_callees(&h.body, &mut all_ev_body_callees);
        for hc in &h.calls {
            all_ev_body_callees.insert(hc.clone());
        }
    }
    for callee in &ev.calls {
        if !all_ev_body_callees.contains(callee) {
            emit_header_call(&mut gen, &mode, callee, &var_types, None, "            ", out);
        }
    }

    // Dispatch handlers: check exact state match first, then `state_parent_map` ancestor fallback!
    let first_res = var_types.first().and_then(|bv| match &bv.ty {
        ValueType::Resource { name, .. } => {
            let r = spec.resources.iter().find(|r| r.name == *name)?;
            if r.states.is_empty() {
                None
            } else {
                Some((bv.zig_ident.clone(), name.clone()))
            }
        }
        _ => None,
    });

    if let Some((rvar, rname)) = first_res {
        let rp = res_type_ident(spec, &rname);
        let mut state_handlers: Vec<&EventHandler> = Vec::new();
        let mut wildcard_handlers: Vec<&EventHandler> = Vec::new();
        for h in &ev.handlers {
            if h.state_name.is_empty() || h.state_name == "*" {
                wildcard_handlers.push(h);
            } else {
                state_handlers.push(h);
            }
        }

        if !state_handlers.is_empty() {
            out.push_str("            var __handled_state = false;\n");
            // Pass 1: exact state match
            for (hi, h) in state_handlers.iter().enumerate() {
                let kw = if hi == 0 { "if" } else { "else if" };
                out.push_str(&format!(
                    "            {} ({}.state == {}State.{}) {{\n                __handled_state = true;\n",
                    kw,
                    rvar,
                    rp,
                    zig_enum_member(&h.state_name)
                ));
                emit_event_handler_branch(&mut gen, &mode, h, &mut var_types, "                ", out);
                out.push_str("            }\n");
            }
            // Pass 2: `state_parent_map` transitive match if not explicitly handled
            out.push_str("            if (!__handled_state) {\n");
            for (hi, h) in state_handlers.iter().enumerate() {
                let kw = if hi == 0 { "if" } else { "else if" };
                out.push_str(&format!(
                    "                {} ({}.state.matches({}State.{})) {{\n",
                    kw,
                    rvar,
                    rp,
                    zig_enum_member(&h.state_name)
                ));
                emit_event_handler_branch(&mut gen, &mode, h, &mut var_types, "                    ", out);
                out.push_str("                }\n");
            }
            out.push_str("            }\n");
        }
        for h in wildcard_handlers {
            emit_event_handler_branch(&mut gen, &mode, h, &mut var_types, "            ", out);
        }
    } else {
        for h in &ev.handlers {
            emit_event_handler_branch(&mut gen, &mode, h, &mut var_types, "            ", out);
        }
    }

    out.push_str("            break :__body_blk true;\n        };\n");

    if ev.idempotent {
        out.push_str(&format!(
            "        if (__ev_ik.len > 0) {{\n\
             \x20           if (!__ev_ok) {{\n\
             \x20               self.releaseIdempotency(arena, {}, __ev_ik);\n\
             \x20           }} else {{\n\
             \x20               self.completeIdempotency(arena, {}, __ev_ik, \"Ok\");\n\
             \x20           }}\n\
             \x20       }}\n",
            zig_str_lit(&ev_scope),
            zig_str_lit(&ev_scope)
        ));
    }

    out.push_str("        return __ev_ok;\n    }\n\n");
}

fn emit_event_handler_branch(
    gen: &mut StmtGen,
    mode: &FlowMode,
    h: &EventHandler,
    var_types: &mut Vec<BoundVar>,
    ind: &str,
    out: &mut String,
) {
    let saved = var_types.len();
    emit_zig_stmts(gen, mode, &h.body, var_types, None, None, ind, out);
    let mut body_callees = HashSet::new();
    collect_body_callees(&h.body, &mut body_callees);
    for hc in &h.calls {
        if !body_callees.contains(hc) {
            emit_header_call(gen, mode, hc, var_types, None, ind, out);
        }
    }
    let mut body_spawns = HashSet::new();
    collect_body_spawns(&h.body, &mut body_spawns);
    for sp in &h.spawns {
        if !body_spawns.contains(sp) {
            emit_header_spawn(gen, mode, sp, var_types, None, ind, out);
        }
    }
    var_types.truncate(saved);
}

/* ==================== 4. Unified Statement Emitter ==================== */

#[allow(clippy::too_many_arguments)]
pub fn emit_zig_stmts(
    gen: &mut StmtGen,
    mode: &FlowMode,
    stmts: &[Stmt],
    var_types: &mut Vec<BoundVar>,
    active_tx: Option<&ActiveTx>,
    hoisted: Option<&BTreeMap<usize, String>>,
    ind: &str,
    out: &mut String,
) {
    let in_tx = active_tx.is_some();
    let in_comp = matches!(mode, FlowMode::Action { in_comp: true, .. });
    let (caller_actor_expr, jwt_groups_expr, tc_ptr_expr) = match mode {
        FlowMode::Action { .. } => ("actor", "jwt_groups", "tc"),
        FlowMode::Event { .. } => ("\"\"", "&.{}", "&tc"),
    };
    let tx_conn_expr = if in_tx { "__tx" } else { "null" };

    let mut i = 0;
    while i < stmts.len() {
        if !in_tx && !in_comp {
            let batch_len = parallel_call_batch_len(gen.spec, stmts, i);
            if batch_len >= 2 {
                emit_zig_parallel_batch(
                    gen,
                    mode,
                    &stmts[i..i + batch_len],
                    var_types,
                    tc_ptr_expr,
                    ind,
                    out,
                );
                i += batch_len;
                continue;
            }
        }
        let st = &stmts[i];
        let st_key = st as *const Stmt as usize;
        i += 1;

        match &st.kind {
            StmtKind::Assume { cond } => {
                let id = gen.fresh_id();
                let ov_name = format!("__ov_{}", id);
                let needs_ov = expr_needs_overflow_flag(cond);
                if needs_ov {
                    out.push_str(&format!(
                        "{}var {}: bool = false;\n{}_ = .{{ &{} }};\n",
                        ind, ov_name, ind, ov_name
                    ));
                }
                let ctx = ExprCtx {
                    vars: var_types,
                    tx_conn_expr,
                    caller_actor_expr,
                    jwt_groups_expr,
                    ov_var: if needs_ov { Some(&ov_name) } else { None },
                };
                let c = emit_bool_expr(cond, &ctx, gen.spec);
                let fail_cat = assume_fail_cat(mode);
                if let Some(tx) = active_tx {
                    let tx_fail = if fail_cat == "InvalidState" {
                        "TxFail.InvalidState"
                    } else {
                        "TxFail.Rule"
                    };
                    if needs_ov {
                        out.push_str(&format!(
                            "{}{{ const __c_{} = {}; if ({} or !(__c_{})) {{ __tx_err = {}; break :{}; }} }}\n",
                            ind, id, c, ov_name, id, tx_fail, tx.blk_label
                        ));
                    } else {
                        out.push_str(&format!(
                            "{}if (!({})) {{ __tx_err = {}; break :{}; }}\n",
                            ind, c, tx_fail, tx.blk_label
                        ));
                    }
                } else if needs_ov {
                    out.push_str(&format!(
                        "{}{{ const __c_{} = {}; if ({} or !(__c_{})) {}; }}\n",
                        ind,
                        id,
                        c,
                        ov_name,
                        id,
                        emit_break_outcome(mode, fail_cat)
                    ));
                } else {
                    out.push_str(&format!(
                        "{}if (!({})) {};\n",
                        ind,
                        c,
                        emit_break_outcome(mode, fail_cat)
                    ));
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let id = gen.fresh_id();
                let ov_name = format!("__ov_{}", id);
                let needs_ov = expr_needs_overflow_flag(cond);
                if needs_ov {
                    out.push_str(&format!(
                        "{}var {}: bool = false;\n{}_ = .{{ &{} }};\n",
                        ind, ov_name, ind, ov_name
                    ));
                }
                let ctx = ExprCtx {
                    vars: var_types,
                    tx_conn_expr,
                    caller_actor_expr,
                    jwt_groups_expr,
                    ov_var: if needs_ov { Some(&ov_name) } else { None },
                };
                let c = emit_bool_expr(cond, &ctx, gen.spec);
                let cond_var = format!("__if_{}", id);
                out.push_str(&format!("{}const {} = {};\n", ind, cond_var, c));
                if needs_ov {
                    if let Some(tx) = active_tx {
                        out.push_str(&format!(
                            "{}if ({}) {{ __tx_err = TxFail.Rule; break :{}; }}\n",
                            ind, ov_name, tx.blk_label
                        ));
                    } else {
                        out.push_str(&format!(
                            "{}if ({}) {};\n",
                            ind,
                            ov_name,
                            emit_break_outcome(mode, "RuleViolation")
                        ));
                    }
                }
                out.push_str(&format!("{}if ({}) {{\n", ind, cond_var));
                let saved = var_types.len();
                emit_zig_stmts(
                    gen,
                    mode,
                    then_body,
                    var_types,
                    active_tx,
                    None,
                    &format!("{}    ", ind),
                    out,
                );
                var_types.truncate(saved);
                if !else_body.is_empty() {
                    out.push_str(&format!("{}}} else {{\n", ind));
                    emit_zig_stmts(
                        gen,
                        mode,
                        else_body,
                        var_types,
                        active_tx,
                        None,
                        &format!("{}    ", ind),
                        out,
                    );
                    var_types.truncate(saved);
                }
                out.push_str(&format!("{}}}\n", ind));
            }
            StmtKind::Tx { locks, body, .. } => {
                if let Some(outer_tx) = active_tx {
                    // Nested `tx` block: reuse outer `__tx` and outer `__tx_dirty_*` maps without shadowing!
                    emit_tx_locks(gen, locks, var_types, outer_tx, ind, out);
                    emit_zig_stmts(gen, mode, body, var_types, Some(outer_tx), hoisted, ind, out);
                } else {
                    // Outermost `tx` block
                    let tx_id = gen.fresh_id();
                    let blk_label = format!("__tx_blk_{}", tx_id);
                    let mut touched_map = BTreeMap::new();
                    let mut scan_vars = var_types.clone();
                    collect_tx_touched_resources(gen.spec, body, &mut scan_vars, &mut touched_map);
                    let touched_res_idxs: Vec<usize> = touched_map.keys().copied().collect();

                    let mut hoisted_map = BTreeMap::new();
                    let mut vars_after_hoist = var_types.clone();
                    hoist_tx_let_bindings(gen, body, &mut hoisted_map, &mut vars_after_hoist, ind, out);

                    let db_break = emit_break_outcome(mode, "ResourceUnavailable");
                    out.push_str(&format!(
                        "{}{{\n\
                         {}    var __tx_err: ?TxFail = null;\n\
                         {}    const __tx = self.pg_pool.acquire() catch {};\n\
                         {}    defer self.pg_pool.release(__tx);\n\
                         {}    __tx.simpleQuery(\"BEGIN\") catch {};\n",
                        ind, ind, ind, db_break, ind, ind, db_break
                    ));
                    for &ri in &touched_res_idxs {
                        let rp = res_type_ident(gen.spec, &gen.spec.resources[ri].name);
                        out.push_str(&format!(
                            "{}    var __tx_dirty_{}: std.StringHashMapUnmanaged({}) = .empty;\n\
                             {}    _ = .{{ &__tx_dirty_{} }};\n",
                            ind, ri, rp, ind, ri
                        ));
                    }
                    out.push_str(&format!("{}    {}: {{\n", ind, blk_label));

                    let active = ActiveTx {
                        blk_label: blk_label.clone(),
                        touched_res_idxs: touched_res_idxs.clone(),
                    };
                    let inner_ind = format!("{}        ", ind);
                    emit_tx_locks(gen, locks, var_types, &active, &inner_ind, out);
                    emit_zig_stmts(
                        gen,
                        mode,
                        body,
                        var_types,
                        Some(&active),
                        Some(&hoisted_map),
                        &inner_ind,
                        out,
                    );

                    // Commit-time `validate()` across all modified/created/upserted rows + DB quantifier rules!
                    emit_tx_commit_validation(gen, &active, &inner_ind, out);
                    out.push_str(&format!("{}    }}\n", ind));

                    let conflict_break = emit_break_outcome(mode, "ConcurrencyConflict");
                    let rule_break = emit_break_outcome(mode, "RuleViolation");
                    let invalid_break = emit_break_outcome(mode, assume_fail_cat(mode));
                    let not_found_break = emit_break_outcome(mode, "NotFound");

                    out.push_str(&format!(
                        "{}    if (__tx_err) |te| {{\n\
                         {}        _ = __tx.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                         {}        switch (te) {{\n\
                         {}            TxFail.Conflict => {},\n\
                         {}            TxFail.Rule => {},\n\
                         {}            TxFail.InvalidState => {},\n\
                         {}            TxFail.NotFound => {},\n\
                         {}            else => {},\n\
                         {}        }}\n\
                         {}    }}\n\
                         {}    __tx.simpleQuery(\"COMMIT\") catch {{\n\
                         {}        _ = __tx.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                         {}        {};\n\
                         {}    }};\n\
                         {}}}\n",
                        ind,
                        ind,
                        ind,
                        ind,
                        conflict_break,
                        ind,
                        rule_break,
                        ind,
                        invalid_break,
                        ind,
                        not_found_break,
                        ind,
                        db_break,
                        ind,
                        ind,
                        ind,
                        ind,
                        ind,
                        db_break,
                        ind,
                        ind
                    ));
                }
            }
            StmtKind::Assign {
                target_name,
                field_name,
                value,
            } => {
                let bv_opt = var_types
                    .iter()
                    .rev()
                    .find(|v| v.bspec_name == *target_name)
                    .cloned();
                let rvar = bv_opt
                    .as_ref()
                    .map(|v| v.zig_ident.clone())
                    .unwrap_or_else(|| zig_struct_field(target_name));
                let r_opt = bv_opt.as_ref().and_then(|bv| match &bv.ty {
                    ValueType::Resource { name, .. } => {
                        gen.spec.resources.iter().position(|r| r.name == *name)
                    }
                    _ => None,
                });

                let expected_fty = if let Some(ri) = r_opt {
                    let r = &gen.spec.resources[ri];
                    if field_name == "state" && !r.states.is_empty() {
                        ValueType::State { res_idx: ri }
                    } else if field_name == "id" {
                        ValueType::Key
                    } else {
                        r.fields
                            .iter()
                            .find(|f| f.name == *field_name)
                            .map(|f| f.ty.clone())
                            .unwrap_or(ValueType::Unknown)
                    }
                } else {
                    ValueType::Unknown
                };

                let id = gen.fresh_id();
                let ov_name = format!("__ov_{}", id);
                let needs_ov = matches!(expected_fty, ValueType::Int)
                    && !matches!(value.kind, ExprKind::IntLit(_) | ExprKind::Ident { .. } | ExprKind::Field { .. });
                if needs_ov {
                    out.push_str(&format!(
                        "{}var {}: bool = false;\n{}_ = .{{ &{} }};\n",
                        ind, ov_name, ind, ov_name
                    ));
                }
                let ctx = ExprCtx {
                    vars: var_types,
                    tx_conn_expr,
                    caller_actor_expr,
                    jwt_groups_expr,
                    ov_var: if needs_ov { Some(&ov_name) } else { None },
                };
                // Note: foreign-key `ref` fields on a struct store `[]const u8` (`.id` when `value` is a `Resource`!).
                let val_expr = if matches!(expected_fty, ValueType::Resource { .. }) {
                    emit_str_id_expr(value, &ctx, gen.spec)
                } else {
                    emit_typed_value_expr(value, &expected_fty, &ctx, gen.spec)
                };

                let target_field = if field_name == "state" {
                    "state".to_string()
                } else if field_name == "id" {
                    "id".to_string()
                } else {
                    zig_struct_field(field_name)
                };

                if needs_ov {
                    let tmp = format!("__av_{}", id);
                    out.push_str(&format!("{}const {} = {};\n", ind, tmp, val_expr));
                    if let Some(tx) = active_tx {
                        out.push_str(&format!(
                            "{}if ({}) {{ __tx_err = TxFail.Rule; break :{}; }}\n",
                            ind, ov_name, tx.blk_label
                        ));
                    } else {
                        out.push_str(&format!(
                            "{}if ({}) {};\n",
                            ind,
                            ov_name,
                            emit_break_outcome(mode, "RuleViolation")
                        ));
                    }
                    out.push_str(&format!("{}{}.{} = {};\n", ind, rvar, target_field, tmp));
                } else {
                    out.push_str(&format!("{}{}.{} = {};\n", ind, rvar, target_field, val_expr));
                }

                if let Some(ri) = r_opt {
                    let is_ptr = bv_opt.as_ref().is_some_and(|v| v.is_ptr);
                    emit_zig_pg_save(gen, mode, ri, &rvar, is_ptr, active_tx, ind, out);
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
                let is_upsert = matches!(st.kind, StmtKind::Upsert { .. });
                let rp = res_type_ident(gen.spec, res_name);
                let ri_opt = gen.spec.resources.iter().position(|r| r.name == *res_name);
                let pre_hoisted = hoisted.and_then(|m| m.get(&st_key)).cloned();
                let vname = if let Some(ref hname) = pre_hoisted {
                    hname.clone()
                } else {
                    let id = gen.fresh_id();
                    let zname = if let Some(vn) = var_name {
                        format!("v_{}_{}", id, to_snake_raw(vn))
                    } else {
                        format!("__cr_{}_{}", id, to_snake_raw(res_name))
                    };
                    out.push_str(&format!(
                        "{}var {}: {} = .{{}};\n{}_ = .{{ &{} }};\n",
                        ind, zname, rp, ind, zname
                    ));
                    zname
                };
                if pre_hoisted.is_some() {
                    out.push_str(&format!("{}{} = .{{}};\n", ind, vname));
                }

                let mut has_id = false;
                for (fname, fexpr) in fields {
                    if fname == "id" {
                        has_id = true;
                    }
                    let expected_fty = if let Some(ri) = ri_opt {
                        let r = &gen.spec.resources[ri];
                        if fname == "state" && !r.states.is_empty() {
                            ValueType::State { res_idx: ri }
                        } else if fname == "id" {
                            ValueType::Key
                        } else {
                            r.fields
                                .iter()
                                .find(|f| f.name == *fname)
                                .map(|f| f.ty.clone())
                                .unwrap_or(ValueType::Unknown)
                        }
                    } else {
                        ValueType::Unknown
                    };

                    let fid = gen.fresh_id();
                    let ov_name = format!("__ov_{}", fid);
                    let needs_ov = matches!(expected_fty, ValueType::Int)
                        && !matches!(fexpr.kind, ExprKind::IntLit(_) | ExprKind::Ident { .. } | ExprKind::Field { .. });
                    if needs_ov {
                        out.push_str(&format!(
                            "{}var {}: bool = false;\n{}_ = .{{ &{} }};\n",
                            ind, ov_name, ind, ov_name
                        ));
                    }
                    let ctx = ExprCtx {
                        vars: var_types,
                        tx_conn_expr,
                        caller_actor_expr,
                        jwt_groups_expr,
                        ov_var: if needs_ov { Some(&ov_name) } else { None },
                    };
                    let val_s = if matches!(expected_fty, ValueType::Resource { .. }) {
                        emit_str_id_expr(fexpr, &ctx, gen.spec)
                    } else {
                        emit_typed_value_expr(fexpr, &expected_fty, &ctx, gen.spec)
                    };
                    let zfield = if fname == "state" {
                        "state".to_string()
                    } else if fname == "id" {
                        "id".to_string()
                    } else {
                        zig_struct_field(fname)
                    };
                    if needs_ov {
                        let tmp = format!("__fv_{}", fid);
                        out.push_str(&format!("{}const {} = {};\n", ind, tmp, val_s));
                        if let Some(tx) = active_tx {
                            out.push_str(&format!(
                                "{}if ({}) {{ __tx_err = TxFail.Rule; break :{}; }}\n",
                                ind, ov_name, tx.blk_label
                            ));
                        } else {
                            out.push_str(&format!(
                                "{}if ({}) {};\n",
                                ind,
                                ov_name,
                                emit_break_outcome(mode, "RuleViolation")
                            ));
                        }
                        out.push_str(&format!("{}{}.{} = {};\n", ind, vname, zfield, tmp));
                    } else {
                        out.push_str(&format!("{}{}.{} = {};\n", ind, vname, zfield, val_s));
                    }
                }
                if !has_id {
                    out.push_str(&format!(
                        "{}{}.id = std.fmt.allocPrint(arena, \"{}-{{d}}\", .{{g_trace_seq.fetchAdd(1, .monotonic)}}) catch \"id\";\n",
                        ind, vname, sql_raw_ident(res_name)
                    ));
                }
                if let Some(ri) = ri_opt {
                    emit_zig_pg_insert(gen, mode, ri, &vname, is_upsert, active_tx, ind, out);
                }
                if let Some(vn) = var_name {
                    var_types.push(BoundVar {
                        bspec_name: vn.clone(),
                        zig_ident: vname,
                        ty: ValueType::Resource {
                            name: res_name.clone(),
                            res_idx: ri_opt,
                        },
                        is_ptr: false,
                    });
                }
            }
            StmtKind::Delete {
                target_name,
                by_key,
            } => {
                if let Some(kexpr) = by_key {
                    let ri_opt = gen
                        .spec
                        .resources
                        .iter()
                        .position(|r| r.name == *target_name);
                    let id = gen.fresh_id();
                    let ov_name = format!("__ov_{}", id);
                    let kty = infer_expr_type(kexpr, var_types, gen.spec);
                    let needs_ov = matches!(kty, ValueType::Int) && expr_needs_overflow_flag(kexpr);
                    if needs_ov {
                        out.push_str(&format!(
                            "{}var {}: bool = false;\n{}_ = .{{ &{} }};\n",
                            ind, ov_name, ind, ov_name
                        ));
                    }
                    let ctx = ExprCtx {
                        vars: var_types,
                        tx_conn_expr,
                        caller_actor_expr,
                        jwt_groups_expr,
                        ov_var: if needs_ov { Some(&ov_name) } else { None },
                    };
                    let key_str = emit_str_id_expr(kexpr, &ctx, gen.spec);
                    let key_var = format!("__dk_{}", id);
                    out.push_str(&format!("{}const {}: []const u8 = {};\n", ind, key_var, key_str));
                    if needs_ov {
                        if let Some(tx) = active_tx {
                            out.push_str(&format!(
                                "{}if ({}) {{ __tx_err = TxFail.Rule; break :{}; }}\n",
                                ind, ov_name, tx.blk_label
                            ));
                        } else {
                            out.push_str(&format!(
                                "{}if ({}) {};\n",
                                ind,
                                ov_name,
                                emit_break_outcome(mode, "RuleViolation")
                            ));
                        }
                    }
                    let tbl = sql_zig_quote(target_name);
                    // Also match single-column TEXT unique index (e.g. `delete ConversionCancellation by(conv_id)`)
                    let single_uniq_text_col = ri_opt.and_then(|ri| {
                        let r = &gen.spec.resources[ri];
                        r.indexes.iter().find_map(|ix| {
                            if ix.is_unique && ix.columns.len() == 1 {
                                let cname = &ix.columns[0];
                                let is_text = r.fields.iter().any(|f| {
                                    f.name == *cname
                                        && matches!(
                                            f.ty,
                                            ValueType::Key
                                                | ValueType::Actor
                                                | ValueType::Resource { .. }
                                        )
                                });
                                if is_text {
                                    Some(sql_zig_quote(cname))
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        })
                    });
                    let del_sql = if let Some(ref ucol) = single_uniq_text_col {
                        format!(
                            "DELETE FROM {} WHERE \\\"id\\\" = $1 OR {} = $1 RETURNING \\\"id\\\"",
                            tbl, ucol
                        )
                    } else {
                        format!("DELETE FROM {} WHERE \\\"id\\\" = $1 RETURNING \\\"id\\\"", tbl)
                    };
                    if let Some(tx) = active_tx {
                        out.push_str(&format!(
                            "{}{{\n\
                             {}    const __dr = __tx.query(arena, \"{}\", &.{{ {} }}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n",
                            ind, ind, del_sql, key_var, tx.blk_label
                        ));
                        if let Some(ri) = ri_opt {
                            if tx.touched_res_idxs.contains(&ri) {
                                out.push_str(&format!(
                                    "{}    _ = __tx_dirty_{}.remove({});\n\
                                     {}    for (__dr.rows) |__drow| _ = __tx_dirty_{}.remove(__drow.getIdxStr(0));\n",
                                    ind, ri, key_var, ind, ri
                                ));
                            }
                        } else {
                            out.push_str(&format!("{}    _ = __dr;\n", ind));
                        }
                        out.push_str(&format!("{}}}\n", ind));
                    } else {
                        let db_break = emit_break_outcome(mode, "ResourceUnavailable");
                        out.push_str(&format!(
                            "{}{{\n\
                             {}    const __dc = self.pg_pool.acquire() catch {};\n\
                             {}    defer self.pg_pool.release(__dc);\n\
                             {}    _ = __dc.query(arena, \"{}\", &.{{ {} }}) catch {};\n\
                             {}}}\n",
                            ind, ind, db_break, ind, ind, del_sql, key_var, db_break, ind
                        ));
                    }
                } else if let Some(bv) = var_types
                    .iter()
                    .rev()
                    .find(|v| v.bspec_name == *target_name)
                    .cloned()
                {
                    if let ValueType::Resource { name: rname, .. } = &bv.ty {
                        let tbl = sql_zig_quote(rname);
                        let ri_opt = gen.spec.resources.iter().position(|r| r.name == *rname);
                        if let Some(tx) = active_tx {
                            out.push_str(&format!(
                                "{}_ = __tx.query(arena, \"DELETE FROM {} WHERE \\\"id\\\" = $1\", &.{{ {}.id }}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n",
                                ind, tbl, bv.zig_ident, tx.blk_label
                            ));
                            if let Some(ri) = ri_opt {
                                if tx.touched_res_idxs.contains(&ri) {
                                    out.push_str(&format!(
                                        "{}_ = __tx_dirty_{}.remove({}.id);\n",
                                        ind, ri, bv.zig_ident
                                    ));
                                }
                            }
                        } else {
                            let db_break = emit_break_outcome(mode, "ResourceUnavailable");
                            out.push_str(&format!(
                                "{}{{\n\
                                 {}    const __dc = self.pg_pool.acquire() catch {};\n\
                                 {}    defer self.pg_pool.release(__dc);\n\
                                 {}    _ = __dc.query(arena, \"DELETE FROM {} WHERE \\\"id\\\" = $1\", &.{{ {}.id }}) catch {};\n\
                                 {}}}\n",
                                ind, ind, db_break, ind, ind, tbl, bv.zig_ident, db_break, ind
                            ));
                        }
                    }
                }
            }
            StmtKind::Query {
                var_name,
                res_name,
                filter_cols,
                filter_values,
            } => {
                let rp = res_type_ident(gen.spec, res_name);
                let ri_opt = gen.spec.resources.iter().position(|r| r.name == *res_name);
                let pre_hoisted = hoisted.and_then(|m| m.get(&st_key)).cloned();
                let vname = if let Some(ref hname) = pre_hoisted {
                    hname.clone()
                } else {
                    let id = gen.fresh_id();
                    let zname = if let Some(vn) = var_name {
                        format!("v_{}_{}", id, to_snake_raw(vn))
                    } else {
                        format!("__q_{}_{}", id, to_snake_raw(res_name))
                    };
                    out.push_str(&format!(
                        "{}var {}: {} = .{{}};\n{}_ = .{{ &{} }};\n",
                        ind, zname, rp, ind, zname
                    ));
                    zname
                };
                emit_zig_pg_query_single(
                    gen,
                    mode,
                    res_name,
                    filter_cols,
                    filter_values,
                    var_types,
                    &vname,
                    active_tx,
                    ind,
                    out,
                );
                if let Some(vn) = var_name {
                    var_types.push(BoundVar {
                        bspec_name: vn.clone(),
                        zig_ident: vname,
                        ty: ValueType::Resource {
                            name: res_name.clone(),
                            res_idx: ri_opt,
                        },
                        is_ptr: false,
                    });
                }
            }
            StmtKind::ForQuery {
                var_name,
                res_name,
                filter_cols,
                filter_values,
                body,
            } => {
                let id = gen.fresh_id();
                let vec_name = format!("__fq_{}_{}", id, to_snake_raw(var_name));
                let rv = format!("v_{}_{}", id, to_snake_raw(var_name));
                let ri_opt = gen.spec.resources.iter().position(|r| r.name == *res_name);
                emit_zig_pg_query_slice(
                    gen,
                    mode,
                    res_name,
                    filter_cols,
                    filter_values,
                    var_types,
                    &vec_name,
                    active_tx,
                    ind,
                    out,
                );
                out.push_str(&format!(
                    "{}for ({}) |*{}| {{\n{}    _ = .{{ {} }};\n",
                    ind, vec_name, rv, ind, rv
                ));
                let saved = var_types.len();
                var_types.push(BoundVar {
                    bspec_name: var_name.clone(),
                    zig_ident: rv,
                    ty: ValueType::Resource {
                        name: res_name.clone(),
                        res_idx: ri_opt,
                    },
                    is_ptr: true,
                });
                emit_zig_stmts(
                    gen,
                    mode,
                    body,
                    var_types,
                    active_tx,
                    None,
                    &format!("{}    ", ind),
                    out,
                );
                var_types.truncate(saved);
                out.push_str(&format!("{}}}\n", ind));
            }
            StmtKind::Spawn {
                event_name, args, ..
            } => {
                emit_spawn_stmt(gen, mode, event_name, args, var_types, active_tx, ind, out);
            }
            StmtKind::Call {
                callee,
                args,
                retries,
                best_effort,
                has_arg_list,
            } => {
                let call_id = gen.fresh_id();
                let cp = act_type_prefix(gen.spec, callee);
                let csn = fn_slug(callee);
                let callee_act = gen.spec.actions.iter().find(|a| a.name == *callee);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                let call_args = emit_call_arg_bindings(
                    gen,
                    mode,
                    callee_act,
                    args,
                    *has_arg_list,
                    var_types,
                    active_tx,
                    ind,
                    out,
                );
                let rname = format!("__cr_{}", call_id);
                out.push_str(&format!(
                    "{}var {}: {}Result = .{{ .outcome = .Ok }};\n\
                     {}for (0..{}) |_| {{\n\
                     {}    {} = self.httpCall_{}(arena, {}{});\n\
                     {}    if ({}.outcome == .Ok) break;\n\
                     {}}}\n",
                    ind,
                    rname,
                    cp,
                    ind,
                    retries + 1,
                    ind,
                    rname,
                    csn,
                    tc_ptr_expr,
                    call_args,
                    ind,
                    rname,
                    ind
                ));
                if !is_be {
                    out.push_str(&format!("{}if ({}.outcome != .Ok) {{\n", ind, rname));
                    if active_tx.is_some() {
                        out.push_str(&format!("{}    _ = __tx.simpleQuery(\"ROLLBACK\") catch {{}};\n", ind));
                    }
                    emit_zig_failure_dispatch(
                        gen,
                        mode,
                        callee_act,
                        var_types,
                        &rname,
                        &format!("{}    ", ind),
                        out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
            }
            StmtKind::LetCall {
                var_name,
                callee,
                args,
                retries,
                best_effort,
                has_arg_list,
            } => {
                let call_id = gen.fresh_id();
                let cp = act_type_prefix(gen.spec, callee);
                let csn = fn_slug(callee);
                let callee_act = gen.spec.actions.iter().find(|a| a.name == *callee);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                let c_ret = callee_act
                    .and_then(|a| a.return_type.clone())
                    .unwrap_or(ValueType::Int);
                let call_args = emit_call_arg_bindings(
                    gen,
                    mode,
                    callee_act,
                    args,
                    *has_arg_list,
                    var_types,
                    active_tx,
                    ind,
                    out,
                );
                let rname = format!("__lcr_{}", call_id);
                out.push_str(&format!(
                    "{}var {}: {}Result = .{{ .outcome = .Ok }};\n\
                     {}for (0..{}) |_| {{\n\
                     {}    {} = self.httpCall_{}(arena, {}{});\n\
                     {}    if ({}.outcome == .Ok) break;\n\
                     {}}}\n",
                    ind,
                    rname,
                    cp,
                    ind,
                    retries + 1,
                    ind,
                    rname,
                    csn,
                    tc_ptr_expr,
                    call_args,
                    ind,
                    rname,
                    ind
                ));
                if !is_be {
                    out.push_str(&format!("{}if ({}.outcome != .Ok) {{\n", ind, rname));
                    if active_tx.is_some() {
                        out.push_str(&format!("{}    _ = __tx.simpleQuery(\"ROLLBACK\") catch {{}};\n", ind));
                    }
                    emit_zig_failure_dispatch(
                        gen,
                        mode,
                        callee_act,
                        var_types,
                        &rname,
                        &format!("{}    ", ind),
                        out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
                let pre_hoisted = hoisted.and_then(|m| m.get(&st_key)).cloned();
                let rvar = if let Some(hname) = pre_hoisted {
                    out.push_str(&format!(
                        "{}{} = {}.value orelse {};\n",
                        ind,
                        hname,
                        rname,
                        zig_zero_expr(gen.spec, &c_ret, true)
                    ));
                    hname
                } else {
                    let zname = format!("v_{}_{}", call_id, to_snake_raw(var_name));
                    out.push_str(&format!(
                        "{}var {}: {} = {}.value orelse {};\n{}_ = .{{ &{} }};\n",
                        ind,
                        zname,
                        zig_value_type(gen.spec, &c_ret, true),
                        rname,
                        zig_zero_expr(gen.spec, &c_ret, true),
                        ind,
                        zname
                    ));
                    zname
                };
                var_types.push(BoundVar {
                    bspec_name: var_name.clone(),
                    zig_ident: rvar,
                    ty: c_ret,
                    is_ptr: false,
                });
            }
            StmtKind::Return { value } => match mode {
                FlowMode::Action { act, ret_ty, .. } => {
                    let id = gen.fresh_id();
                    let ret_var = format!("__ret_{}", id);
                    if let Some(rt) = ret_ty {
                        let ov_name = format!("__ov_{}", id);
                        let needs_ov = matches!(rt, ValueType::Int)
                            && !matches!(value.kind, ExprKind::IntLit(_) | ExprKind::Ident { .. } | ExprKind::Field { .. });
                        if needs_ov {
                            out.push_str(&format!(
                                "{}var {}: bool = false;\n{}_ = .{{ &{} }};\n",
                                ind, ov_name, ind, ov_name
                            ));
                        }
                        let ctx = ExprCtx {
                            vars: var_types,
                            tx_conn_expr,
                            caller_actor_expr,
                            jwt_groups_expr,
                            ov_var: if needs_ov { Some(&ov_name) } else { None },
                        };
                        let v = emit_typed_value_expr(value, rt, &ctx, gen.spec);
                        out.push_str(&format!(
                            "{}const {}: {} = {};\n",
                            ind,
                            ret_var,
                            zig_value_type(gen.spec, rt, true),
                            v
                        ));
                        if needs_ov {
                            if let Some(tx) = active_tx {
                                out.push_str(&format!(
                                    "{}if ({}) {{ __tx_err = TxFail.Rule; break :{}; }}\n",
                                    ind, ov_name, tx.blk_label
                                ));
                            } else {
                                out.push_str(&format!(
                                    "{}if ({}) break :__body_blk .{{ .outcome = .RuleViolation }};\n",
                                    ind, ov_name
                                ));
                            }
                        }
                    }
                    // Header-only spawns on `on Ok` branch before returning
                    if let Some(ok_br) = act
                        .branches
                        .iter()
                        .find(|b| matches!(b.category, ErrorCategory::Ok))
                    {
                        let mut ok_body_spawns = HashSet::new();
                        collect_body_spawns(&ok_br.body, &mut ok_body_spawns);
                        for sp in &ok_br.spawns {
                            if !ok_body_spawns.contains(sp) {
                                emit_header_spawn(gen, mode, sp, var_types, active_tx, ind, out);
                            }
                        }
                    }
                    if let Some(tx) = active_tx {
                        // Validate dirty rows + COMMIT `__tx` cleanly before returning!
                        emit_tx_commit_validation(gen, tx, ind, out);
                        out.push_str(&format!(
                            "{}if (__tx_err != null) break :{};\n\
                             {}__tx.simpleQuery(\"COMMIT\") catch {{ __tx_err = TxFail.Db; break :{}; }};\n",
                            ind, tx.blk_label, ind, tx.blk_label
                        ));
                    }
                    if ret_ty.is_some() {
                        out.push_str(&format!(
                            "{}break :__body_blk .{{ .outcome = .Ok, .value = {} }};\n",
                            ind, ret_var
                        ));
                    } else {
                        out.push_str(&format!("{}break :__body_blk .{{ .outcome = .Ok }};\n", ind));
                    }
                }
                FlowMode::Event => {
                    if let Some(tx) = active_tx {
                        emit_tx_commit_validation(gen, tx, ind, out);
                        out.push_str(&format!(
                            "{}if (__tx_err != null) break :{};\n\
                             {}__tx.simpleQuery(\"COMMIT\") catch {{ __tx_err = TxFail.Db; break :{}; }};\n",
                            ind, tx.blk_label, ind, tx.blk_label
                        ));
                    }
                    out.push_str(&format!("{}break :__body_blk true;\n", ind));
                }
            },
        }
    }
}
