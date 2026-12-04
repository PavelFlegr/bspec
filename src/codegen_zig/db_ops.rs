use std::collections::{BTreeMap, HashSet};

use crate::ast::*;

use super::expr::*;
use super::naming::*;
use super::stmts::*;

/* ==================== 5. PK-Sorted Tx Locks & Commit-Time Validation ==================== */

pub(super) fn emit_tx_locks(
    gen: &mut StmtGen,
    locks: &[String],
    var_types: &[BoundVar],
    tx: &ActiveTx,
    ind: &str,
    out: &mut String,
) {
    let mut table_locks: BTreeMap<String, String> = BTreeMap::new();
    let mut row_locks: BTreeMap<String, (String, Vec<BoundVar>)> = BTreeMap::new();

    for l in locks {
        if let Some(bv) = var_types.iter().rev().find(|v| v.bspec_name == *l) {
            if let ValueType::Resource { name: rname, .. } = &bv.ty {
                let key = res_sql_table(gen.spec, rname);
                let entry = row_locks
                    .entry(key)
                    .or_insert_with(|| (rname.clone(), Vec::new()));
                if !entry.1.iter().any(|x| x.zig_ident == bv.zig_ident) {
                    entry.1.push(bv.clone());
                }
                continue;
            }
        }
        if let Some(res) = gen.spec.resources.iter().find(|r| r.name == *l) {
            table_locks.insert(
                res_sql_table(gen.spec, &res.name),
                res_sql_zig_quote(gen.spec, &res.name),
            );
        }
    }

    for (_raw, tbl_quoted) in table_locks {
        out.push_str(&format!(
            "{}__tx.simpleQuery(\"LOCK TABLE {} IN SHARE ROW EXCLUSIVE MODE\") catch {{ __tx_err = TxFail.Db; break :{}; }};\n",
            ind, tbl_quoted, tx.blk_label
        ));
    }

    for (_raw, (rname, bvs)) in row_locks {
        let tbl = res_sql_zig_quote(gen.spec, &rname);
        let rp = res_type_ident(gen.spec, &rname);
        if bvs.len() == 1 {
            let bv = &bvs[0];
            let deref = if bv.is_ptr { ".*" } else { "" };
            out.push_str(&format!(
                "{}{{\n\
                 {}    const __lr = __tx.query(arena, \"SELECT * FROM {} WHERE \\\"id\\\" = $1 FOR UPDATE\", &.{{ {}.id }}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n\
                 {}    if (__lr.rows.len == 0) {{ __tx_err = TxFail.LockedRowMissing; break :{}; }}\n\
                 {}    {}{} = {}.fromRow(__lr.rows[0]);\n\
                 {}}}\n",
                ind, ind, tbl, bv.zig_ident, tx.blk_label, ind, tx.blk_label, ind, bv.zig_ident, deref, rp, ind
            ));
        } else {
            let id_exprs: Vec<String> = bvs.iter().map(|bv| format!("{}.id", bv.zig_ident)).collect();
            let ids_joined = id_exprs.join(", ");
            let blk = &tx.blk_label;
            out.push_str(&format!(
                "{ind}{{\n\
                 {ind}    var __lock_ids = [_][]const u8{{ {ids_joined} }};\n\
                 {ind}    var __li: usize = 1;\n\
                 {ind}    while (__li < __lock_ids.len) : (__li += 1) {{\n\
                 {ind}        const __lk = __lock_ids[__li];\n\
                 {ind}        var __lj: usize = __li;\n\
                 {ind}        while (__lj > 0 and std.mem.order(u8, __lock_ids[__lj - 1], __lk) == .gt) : (__lj -= 1) {{\n\
                 {ind}            __lock_ids[__lj] = __lock_ids[__lj - 1];\n\
                 {ind}        }}\n\
                 {ind}        __lock_ids[__lj] = __lk;\n\
                 {ind}    }}\n\
                 {ind}    for (__lock_ids, 0..) |__lid, __lidx| {{\n\
                 {ind}        if (__lidx > 0 and std.mem.eql(u8, __lid, __lock_ids[__lidx - 1])) continue;\n\
                 {ind}        const __lr = __tx.query(arena, \"SELECT * FROM {tbl} WHERE \\\"id\\\" = $1 FOR UPDATE\", &.{{ __lid }}) catch {{ __tx_err = TxFail.Db; break :{blk}; }};\n\
                 {ind}        if (__lr.rows.len == 0) {{ __tx_err = TxFail.LockedRowMissing; break :{blk}; }}\n\
                 {ind}        const __loaded = {rp}.fromRow(__lr.rows[0]);\n"
            ));
            for bv in &bvs {
                let deref = if bv.is_ptr { ".*" } else { "" };
                out.push_str(&format!(
                    "{}        if (std.mem.eql(u8, {}.id, __lid)) {}{} = __loaded;\n",
                    ind, bv.zig_ident, bv.zig_ident, deref
                ));
            }
            out.push_str(&format!("{}    }}\n{}}}\n", ind, ind));
        }
    }
}

pub(super) fn emit_tx_commit_validation(
    gen: &StmtGen,
    mode: &FlowMode,
    tx: &ActiveTx,
    ind: &str,
    out: &mut String,
) {
    for &ri in &tx.touched_res_idxs {
        out.push_str(&format!(
            "{}{{\n\
             {}    var __vit = __tx_dirty_{}.valueIterator();\n\
             {}    while (__vit.next()) |__item| {{\n\
             {}        if (!__item.validate()) {{ __tx_err = TxFail.Rule; break :{}; }}\n\
             {}    }}\n\
             {}}}\n",
            ind, ind, ri, ind, ind, tx.blk_label, ind, ind
        ));
    }
    if gen.has_db_rules && !tx.touched_res_idxs.is_empty() {
        let (actor_e, is_sys_e, groups_e, _) = flow_auth_exprs(mode);
        out.push_str(&format!(
            "{}{{\n\
             {}    const __db_ok = self.validateDbRules(arena, __tx, {}, {}, {}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n\
             {}    if (!__db_ok) {{ __tx_err = TxFail.Rule; break :{}; }}\n\
             {}}}\n",
            ind, ind, actor_e, is_sys_e, groups_e, tx.blk_label, ind, tx.blk_label, ind
        ));
    }
}

pub(super) fn emit_acquire_op_conn(
    conn_var: &str,
    opt_var: &str,
    db_break: &str,
    ind: &str,
    out: &mut String,
) {
    out.push_str(&format!(
        "{}const {}: ?*pg.PgConn = if (__pinned_conn == null) (self.pg_pool.acquire() catch {}) else null;\n\
         {}defer if ({}) |__c| self.pg_pool.release(__c);\n\
         {}const {}: *pg.PgConn = __pinned_conn orelse {}.?;\n",
        ind, opt_var, db_break, ind, opt_var, ind, conn_var, opt_var
    ));
}

/* ==================== 6. SQL Save, Insert, Query & Outbox Spawn ==================== */

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_zig_pg_save(
    gen: &StmtGen,
    mode: &FlowMode,
    ri: usize,
    rvar: &str,
    is_ptr: bool,
    prev_snap_var: Option<&str>,
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) {
    let r = &gen.spec.resources[ri];
    let tbl = res_sql_zig_quote(gen.spec, &r.name);
    let mut set_clauses = Vec::new();
    let mut params = Vec::new();
    let mut idx = 1usize;

    if !r.states.is_empty() {
        set_clauses.push(format!("\\\"state\\\" = ${}", idx));
        params.push(format!("{}.state.asStr()", rvar));
        idx += 1;
    }
    for rf in resolve_resource_fields(r) {
        set_clauses.push(format!("{} = ${}", rf.sql_zig_quote(), idx));
        let zf = &rf.zig_field;
        let p = match &rf.decl.ty {
            ValueType::Int => format!("fmtInt(arena, {}.{})", rvar, zf),
            ValueType::Bool => format!("fmtBool({}.{})", rvar, zf),
            ValueType::State { .. } => format!("{}.{}.asStr()", rvar, zf),
            _ => format!("{}.{}", rvar, zf),
        };
        params.push(p);
        idx += 1;
    }
    set_clauses.push("\\\"version\\\" = \\\"version\\\" + 1".to_string());
    let id_p = idx;
    let ver_p = idx + 1;
    params.push(format!("{}.id", rvar));
    params.push(format!("fmtInt(arena, {}.version)", rvar));
    let val_expr = if is_ptr {
        format!("{}.*", rvar)
    } else {
        rvar.to_string()
    };

    if let Some(tx) = active_tx {
        out.push_str(&format!(
            "{}{{\n\
             {}    const __ur = __tx.query(arena, \"UPDATE {} SET {} WHERE \\\"id\\\" = ${} AND \\\"version\\\" = ${}\", &.{{ {} }}) catch |__qe| {{\n\
             {}        __tx_err = if (__qe == pg.PgError.UniqueViolation) TxFail.Conflict else TxFail.Db;\n\
             {}        break :{};\n\
             {}    }};\n\
             {}    if (__ur.rows_affected == 0) {{ __tx_err = TxFail.Conflict; break :{}; }}\n\
             {}    {}.version += 1;\n\
             {}    __tx_dirty_{}.put(arena, {}.id, {}) catch {{ __tx_err = TxFail.OutOfMemory; break :{}; }};\n\
             {}}}\n",
            ind,
            ind,
            tbl,
            set_clauses.join(", "),
            id_p,
            ver_p,
            params.join(", "),
            ind,
            ind,
            tx.blk_label,
            ind,
            ind,
            tx.blk_label,
            ind,
            rvar,
            ind,
            ri,
            rvar,
            val_expr,
            tx.blk_label,
            ind
        ));
    } else {
        let deref = if is_ptr { ".*" } else { "" };
        let restore_stmt = if let Some(sv) = prev_snap_var {
            format!("{}{} = {}; ", rvar, deref, sv)
        } else {
            String::new()
        };
        let rule_break = emit_break_outcome(mode, "RuleViolation");
        let db_break = emit_break_outcome(mode, "ResourceUnavailable");
        let conflict_break = emit_break_outcome(mode, conflict_outcome_cat(mode));
        out.push_str(&format!(
            "{}if (!{}.validate()) {{ {}{}; }}\n\
             {}{{\n",
            ind, rvar, restore_stmt, rule_break, ind
        ));
        let inner = format!("{}    ", ind);
        emit_acquire_op_conn("__sc", "__opt_sc", &format!("{{ {}{}; }}", restore_stmt, db_break), &inner, out);
        if gen.has_db_rules {
            let (actor_e, is_sys_e, groups_e, _) = flow_auth_exprs(mode);
            out.push_str(&format!(
                "{}    __sc.simpleQuery(\"BEGIN\") catch {{ {}{}; }};\n\
                 {}    const __ur = __sc.query(arena, \"UPDATE {} SET {} WHERE \\\"id\\\" = ${} AND \\\"version\\\" = ${}\", &.{{ {} }}) catch |__qe| {{\n\
                 {}        _ = __sc.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                 {}        {}\n\
                 {}        if (__qe == pg.PgError.UniqueViolation) {} else {};\n\
                 {}    }};\n\
                 {}    if (__ur.rows_affected == 0) {{\n\
                 {}        _ = __sc.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                 {}        {}{};\n\
                 {}    }}\n\
                 {}    const __db_ok = self.validateDbRules(arena, __sc, {}, {}, {}) catch {{\n\
                 {}        _ = __sc.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                 {}        {}{};\n\
                 {}    }};\n\
                 {}    if (!__db_ok) {{\n\
                 {}        _ = __sc.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                 {}        {}{};\n\
                 {}    }}\n\
                 {}    __sc.commit() catch {{\n\
                 {}        _ = __sc.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                 {}        {}{};\n\
                 {}    }};\n\
                 {}    {}.version += 1;\n\
                 {}}}\n",
                ind,
                restore_stmt,
                db_break,
                ind,
                tbl,
                set_clauses.join(", "),
                id_p,
                ver_p,
                params.join(", "),
                ind,
                ind,
                restore_stmt,
                ind,
                conflict_break,
                db_break,
                ind,
                ind,
                ind,
                ind,
                restore_stmt,
                conflict_break,
                ind,
                ind,
                actor_e,
                is_sys_e,
                groups_e,
                ind,
                ind,
                restore_stmt,
                db_break,
                ind,
                ind,
                ind,
                ind,
                restore_stmt,
                rule_break,
                ind,
                ind,
                ind,
                ind,
                restore_stmt,
                db_break,
                ind,
                ind,
                rvar,
                ind
            ));
        } else {
            out.push_str(&format!(
                "{}    const __ur = __sc.query(arena, \"UPDATE {} SET {} WHERE \\\"id\\\" = ${} AND \\\"version\\\" = ${}\", &.{{ {} }}) catch |__qe| {{\n\
                 {}        {}\n\
                 {}        if (__qe == pg.PgError.UniqueViolation) {} else {};\n\
                 {}    }};\n\
                 {}    if (__ur.rows_affected == 0) {{ {}{}; }}\n\
                 {}    {}.version += 1;\n\
                 {}}}\n",
                ind,
                tbl,
                set_clauses.join(", "),
                id_p,
                ver_p,
                params.join(", "),
                ind,
                restore_stmt,
                ind,
                conflict_break,
                db_break,
                ind,
                ind,
                restore_stmt,
                conflict_break,
                ind,
                rvar,
                ind
            ));
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_zig_pg_insert(
    gen: &StmtGen,
    mode: &FlowMode,
    ri: usize,
    rvar: &str,
    is_upsert: bool,
    specified_fields: &HashSet<&str>,
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) {
    let r = &gen.spec.resources[ri];
    let tbl = res_sql_zig_quote(gen.spec, &r.name);
    let rp = res_type_ident(gen.spec, &r.name);
    let rfields = resolve_resource_fields(r);
    let mut cols = vec!["\\\"id\\\"".to_string()];
    let mut vals = vec!["$1".to_string()];
    let mut params = vec![format!("{}.id", rvar)];
    let mut idx = 2usize;

    if !r.states.is_empty() {
        cols.push("\\\"state\\\"".to_string());
        vals.push(format!("${}", idx));
        params.push(format!("{}.state.asStr()", rvar));
        idx += 1;
    }
    for rf in &rfields {
        cols.push(rf.sql_zig_quote());
        vals.push(format!("${}", idx));
        let zf = &rf.zig_field;
        let p = match &rf.decl.ty {
            ValueType::Int => format!("fmtInt(arena, {}.{})", rvar, zf),
            ValueType::Bool => format!("fmtBool({}.{})", rvar, zf),
            ValueType::State { .. } => format!("{}.{}.asStr()", rvar, zf),
            _ => format!("{}.{}", rvar, zf),
        };
        params.push(p);
        idx += 1;
    }

    let sql = if is_upsert {
        let conflict = r
            .indexes
            .iter()
            .find(|ix| {
                ix.is_unique
                    && !ix.columns.is_empty()
                    && ix.columns.iter().all(|c| specified_fields.contains(c.as_str()))
            })
            .map(|ix| {
                ix.columns
                    .iter()
                    .map(|c| res_col_zig_quote(r, c))
                    .collect::<Vec<_>>()
                    .join(", ")
            })
            .unwrap_or_else(|| "\\\"id\\\"".to_string());

        let mut excl = Vec::new();
        if !r.states.is_empty() && specified_fields.contains("state") {
            excl.push("\\\"state\\\" = EXCLUDED.\\\"state\\\"".to_string());
        }
        for rf in &rfields {
            if specified_fields.contains(rf.decl.name.as_str()) {
                let c = rf.sql_zig_quote();
                excl.push(format!("{} = EXCLUDED.{}", c, c));
            }
        }
        excl.push(format!("\\\"version\\\" = {}.\\\"version\\\" + 1", tbl));
        format!(
            "INSERT INTO {} ({}) VALUES ({}) ON CONFLICT ({}) DO UPDATE SET {} RETURNING *",
            tbl,
            cols.join(", "),
            vals.join(", "),
            conflict,
            excl.join(", ")
        )
    } else {
        format!(
            "INSERT INTO {} ({}) VALUES ({}) RETURNING *",
            tbl,
            cols.join(", "),
            vals.join(", ")
        )
    };

    if let Some(tx) = active_tx {
        out.push_str(&format!(
            "{}{{\n\
             {}    const __ir = __tx.query(arena, \"{}\", &.{{ {} }}) catch |__qe| {{\n\
             {}        __tx_err = if (__qe == pg.PgError.UniqueViolation) TxFail.Conflict else TxFail.Db;\n\
             {}        break :{};\n\
             {}    }};\n\
             {}    if (__ir.rows.len > 0) {} = {}.fromRow(__ir.rows[0]);\n\
             {}    __tx_dirty_{}.put(arena, {}.id, {}) catch {{ __tx_err = TxFail.OutOfMemory; break :{}; }};\n\
             {}}}\n",
            ind,
            ind,
            sql,
            params.join(", "),
            ind,
            ind,
            tx.blk_label,
            ind,
            ind,
            rvar,
            rp,
            ind,
            ri,
            rvar,
            rvar,
            tx.blk_label,
            ind
        ));
    } else {
        let rule_break = emit_break_outcome(mode, "RuleViolation");
        let db_break = emit_break_outcome(mode, "ResourceUnavailable");
        let conflict_break = emit_break_outcome(mode, conflict_outcome_cat(mode));
        if !is_upsert {
            out.push_str(&format!("{}if (!{}.validate()) {};\n", ind, rvar, rule_break));
        }
        out.push_str(&format!("{}{{\n", ind));
        let inner = format!("{}    ", ind);
        emit_acquire_op_conn("__ic", "__opt_ic", &db_break, &inner, out);
        if gen.has_db_rules || is_upsert {
            let (actor_e, is_sys_e, groups_e, _) = flow_auth_exprs(mode);
            out.push_str(&format!(
                "{}    __ic.simpleQuery(\"BEGIN\") catch {};\n\
                 {}    const __ir = __ic.query(arena, \"{}\", &.{{ {} }}) catch |__qe| {{\n\
                 {}        _ = __ic.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                 {}        if (__qe == pg.PgError.UniqueViolation) {} else {};\n\
                 {}    }};\n\
                 {}    if (__ir.rows.len > 0) {} = {}.fromRow(__ir.rows[0]);\n\
                 {}    if (!{}.validate()) {{\n\
                 {}        _ = __ic.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                 {}        {};\n\
                 {}    }}\n",
                ind,
                db_break,
                ind,
                sql,
                params.join(", "),
                ind,
                ind,
                conflict_break,
                db_break,
                ind,
                ind,
                rvar,
                rp,
                ind,
                rvar,
                ind,
                ind,
                rule_break,
                ind
            ));
            if gen.has_db_rules {
                out.push_str(&format!(
                    "{}    const __db_ok = self.validateDbRules(arena, __ic, {}, {}, {}) catch {{\n\
                     {}        _ = __ic.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                     {}        {};\n\
                     {}    }};\n\
                     {}    if (!__db_ok) {{\n\
                     {}        _ = __ic.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                     {}        {};\n\
                     {}    }}\n",
                    ind, actor_e, is_sys_e, groups_e, ind, ind, db_break, ind, ind, ind, ind, rule_break, ind
                ));
            }
            out.push_str(&format!(
                "{}    __ic.commit() catch {{\n\
                 {}        _ = __ic.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                 {}        {};\n\
                 {}    }};\n\
                 {}}}\n",
                ind, ind, ind, db_break, ind, ind
            ));
        } else {
            out.push_str(&format!(
                "{}    const __ir = __ic.query(arena, \"{}\", &.{{ {} }}) catch |__qe| {{\n\
                 {}        if (__qe == pg.PgError.UniqueViolation) {} else {};\n\
                 {}    }};\n\
                 {}    if (__ir.rows.len > 0) {} = {}.fromRow(__ir.rows[0]);\n\
                 {}}}\n",
                ind,
                sql,
                params.join(", "),
                ind,
                conflict_break,
                db_break,
                ind,
                ind,
                rvar,
                rp,
                ind
            ));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn build_query_sql_and_params(
    gen: &mut StmtGen,
    mode: &FlowMode,
    res_name: &str,
    filter_cols: &[String],
    filter_values: &[Option<Expr>],
    var_types: &[BoundVar],
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) -> (String, Vec<String>) {
    let tbl = res_sql_zig_quote(gen.spec, res_name);
    let ri_opt = gen.spec.resources.iter().position(|r| r.name == res_name);
    let res = ri_opt.map(|ri| &gen.spec.resources[ri]);
    let mut where_parts = Vec::new();
    let mut params = Vec::new();
    let mut p_idx = 1usize;

    let (caller_actor_expr, caller_is_system_expr, jwt_groups_expr, _) = flow_auth_exprs(mode);
    let tx_conn_expr = if active_tx.is_some() {
        "__tx"
    } else {
        "__pinned_conn"
    };

    for (i, col) in filter_cols.iter().enumerate() {
        let sql_col_q = res
            .map(|r| res_col_zig_quote(r, col))
            .unwrap_or_else(|| format!("\\\"{}\\\"", sql_raw_ident(col)));
        let is_state_machine_col = res.is_some_and(|r| !r.states.is_empty() && col == "state");

        if let Some(expr) = filter_values.get(i).and_then(|o| o.as_ref()) {
            let id = gen.fresh_id();
            let ov_name = format!("__ov_{}", id);
            let ee_name = format!("__ee_{}", id);
            let needs_ov = expr_needs_overflow_flag(expr);
            let can_fail = expr_can_fail(expr, false);
            if needs_ov {
                out.push_str(&format!(
                    "{}var {}: bool = false;\n{}_ = .{{ &{} }};\n",
                    ind, ov_name, ind, ov_name
                ));
            }
            if can_fail {
                out.push_str(&format!(
                    "{}var {}: ?TxFail = null;\n{}_ = .{{ &{} }};\n",
                    ind, ee_name, ind, ee_name
                ));
            }
            let ctx = ExprCtx {
                vars: var_types,
                tx_conn_expr,
                caller_actor_expr,
                caller_is_system_expr,
                jwt_groups_expr,
                ov_var: if needs_ov { Some(&ov_name) } else { None },
                eval_err_var: if can_fail { Some(&ee_name) } else { None },
                use_zig_try: false,
            };

            if is_state_machine_col {
                if let (
                    Some(r),
                    ExprKind::Ident {
                        state_val_idx: Some(si),
                        ..
                    },
                ) = (res, &expr.kind)
                {
                    let matches = matching_state_indices(r, *si);
                    if matches.len() > 1 {
                        let lits: Vec<String> = matches
                            .into_iter()
                            .map(|idx| format!("'{}'", r.states[idx].replace('\'', "''")))
                            .collect();
                        where_parts.push(format!("\\\"state\\\" IN ({})", lits.join(", ")));
                        continue;
                    }
                }
                let st_expr = emit_state_expr(expr, &ctx, gen.spec);
                let p_var = format!("__qp_{}", id);
                out.push_str(&format!(
                    "{}const {}: []const u8 = ({}).asStr();\n",
                    ind, p_var, st_expr
                ));
                if can_fail {
                    emit_eval_err_check(mode, active_tx, &ee_name, ind, out);
                }
                where_parts.push(format!("\\\"state\\\" = ${}", p_idx));
                params.push(p_var);
                p_idx += 1;
            } else {
                let p_val = emit_str_id_expr(expr, &ctx, gen.spec);
                let p_var = format!("__qp_{}", id);
                out.push_str(&format!("{}const {}: []const u8 = {};\n", ind, p_var, p_val));
                if can_fail {
                    emit_eval_err_check(mode, active_tx, &ee_name, ind, out);
                }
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
                where_parts.push(format!("{} = ${}", sql_col_q, p_idx));
                params.push(p_var);
                p_idx += 1;
            }
        } else if let Some(bv) = var_types.iter().rev().find(|v| v.bspec_name == *col) {
            let col_ty = if is_state_machine_col {
                ri_opt.map(|ri| ValueType::State { res_idx: ri })
            } else {
                res.and_then(|r| {
                    r.fields
                        .iter()
                        .find(|f| f.name == *col)
                        .map(|f| f.ty.clone())
                })
                .or_else(|| {
                    if col == "id" {
                        Some(ValueType::Key)
                    } else {
                        None
                    }
                })
            };
            if col_ty.as_ref().is_some_and(|ct| *ct == bv.ty) {
                let ctx = ExprCtx {
                    vars: var_types,
                    tx_conn_expr,
                    caller_actor_expr,
                    caller_is_system_expr,
                    jwt_groups_expr,
                    ov_var: None,
                    eval_err_var: None,
                    use_zig_try: false,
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
                where_parts.push(format!("{} = ${}", sql_col_q, p_idx));
                params.push(emit_str_id_expr(&fake, &ctx, gen.spec));
                p_idx += 1;
            }
        }
    }

    let sql = if where_parts.is_empty() {
        format!("SELECT * FROM {}", tbl)
    } else {
        format!("SELECT * FROM {} WHERE {}", tbl, where_parts.join(" AND "))
    };
    (sql, params)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_zig_pg_query_single(
    gen: &mut StmtGen,
    mode: &FlowMode,
    res_name: &str,
    filter_cols: &[String],
    filter_values: &[Option<Expr>],
    var_types: &[BoundVar],
    dest_var: &str,
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) {
    let rp = res_type_ident(gen.spec, res_name);
    let (base_sql, params) = build_query_sql_and_params(
        gen,
        mode,
        res_name,
        filter_cols,
        filter_values,
        var_types,
        active_tx,
        ind,
        out,
    );
    let sql = format!("{} LIMIT 1", base_sql);
    if let Some(tx) = active_tx {
        out.push_str(&format!(
            "{}{{\n\
             {}    const __qr = __tx.query(arena, \"{}\", &.{{ {} }}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n\
             {}    if (__qr.rows.len == 0) {{ __tx_err = TxFail.NotFound; break :{}; }}\n\
             {}    {} = {}.fromRow(__qr.rows[0]);\n\
             {}}}\n",
            ind,
            ind,
            sql,
            params.join(", "),
            tx.blk_label,
            ind,
            tx.blk_label,
            ind,
            dest_var,
            rp,
            ind
        ));
    } else {
        let db_break = emit_break_outcome(mode, "ResourceUnavailable");
        let nf_break = emit_break_outcome(mode, "NotFound");
        out.push_str(&format!("{}{{\n", ind));
        let inner = format!("{}    ", ind);
        emit_acquire_op_conn("__qc", "__opt_qc", &db_break, &inner, out);
        out.push_str(&format!(
            "{}    const __qr = __qc.query(arena, \"{}\", &.{{ {} }}) catch {};\n\
             {}    if (__qr.rows.len == 0) {};\n\
             {}    {} = {}.fromRow(__qr.rows[0]);\n\
             {}}}\n",
            ind,
            sql,
            params.join(", "),
            db_break,
            ind,
            nf_break,
            ind,
            dest_var,
            rp,
            ind
        ));
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_zig_pg_query_slice(
    gen: &mut StmtGen,
    mode: &FlowMode,
    res_name: &str,
    filter_cols: &[String],
    filter_values: &[Option<Expr>],
    var_types: &[BoundVar],
    dest_var: &str,
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) {
    let rp = res_type_ident(gen.spec, res_name);
    let (sql, params) = build_query_sql_and_params(
        gen,
        mode,
        res_name,
        filter_cols,
        filter_values,
        var_types,
        active_tx,
        ind,
        out,
    );
    if let Some(tx) = active_tx {
        out.push_str(&format!(
            "{}const {}: []{} = blk_{}: {{\n\
             {}    const __qr = __tx.query(arena, \"{}\", &.{{ {} }}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n\
             {}    const __items = arena.alloc({}, __qr.rows.len) catch {{ __tx_err = TxFail.OutOfMemory; break :{}; }};\n\
             {}    for (__qr.rows, 0..) |__r, __ri| __items[__ri] = {}.fromRow(__r);\n\
             {}    break :blk_{} __items;\n\
             {}}};\n",
            ind,
            dest_var,
            rp,
            dest_var,
            ind,
            sql,
            params.join(", "),
            tx.blk_label,
            ind,
            rp,
            tx.blk_label,
            ind,
            rp,
            ind,
            dest_var,
            ind
        ));
    } else {
        let db_break = emit_break_outcome(mode, "ResourceUnavailable");
        out.push_str(&format!("{}const {}: []{} = blk_{}: {{\n", ind, dest_var, rp, dest_var));
        let inner = format!("{}    ", ind);
        emit_acquire_op_conn("__qc", "__opt_qc", &db_break, &inner, out);
        out.push_str(&format!(
            "{}    const __qr = __qc.query(arena, \"{}\", &.{{ {} }}) catch {};\n\
             {}    const __items = arena.alloc({}, __qr.rows.len) catch {};\n\
             {}    for (__qr.rows, 0..) |__r, __ri| __items[__ri] = {}.fromRow(__r);\n\
             {}    break :blk_{} __items;\n\
             {}}};\n",
            ind,
            sql,
            params.join(", "),
            db_break,
            ind,
            rp,
            db_break,
            ind,
            rp,
            ind,
            dest_var,
            ind
        ));
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_spawn_stmt(
    gen: &mut StmtGen,
    mode: &FlowMode,
    event_name: &str,
    args: &[Expr],
    var_types: &[BoundVar],
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) {
    let (caller_actor_expr, caller_is_system_expr, jwt_groups_expr, _) = flow_auth_exprs(mode);
    let tc_hdr_expr = "tc.headerStr()";
    let tx_conn_expr = if active_tx.is_some() {
        "__tx"
    } else {
        "__pinned_conn"
    };
    let ev_decl = gen.spec.events.iter().find(|e| e.name == event_name);

    let id = gen.fresh_id();
    let ov_name = format!("__ov_{}", id);
    let ee_name = format!("__ee_{}", id);
    let any_ov = args.iter().any(expr_needs_overflow_flag);
    let any_fail = args.iter().any(|a| expr_can_fail(a, false));
    if any_ov {
        out.push_str(&format!(
            "{}var {}: bool = false;\n{}_ = .{{ &{} }};\n",
            ind, ov_name, ind, ov_name
        ));
    }
    if any_fail {
        out.push_str(&format!(
            "{}var {}: ?TxFail = null;\n{}_ = .{{ &{} }};\n",
            ind, ee_name, ind, ee_name
        ));
    }
    let ctx = ExprCtx {
        vars: var_types,
        tx_conn_expr,
        caller_actor_expr,
        caller_is_system_expr,
        jwt_groups_expr,
        ov_var: if any_ov { Some(&ov_name) } else { None },
        eval_err_var: if any_fail { Some(&ee_name) } else { None },
        use_zig_try: false,
    };

    out.push_str(&format!(
        "{}{{\n\
         {}    var __arr_w: Io.Writer.Allocating = .init(arena);\n\
         {}    __arr_w.writer.writeAll(\"[\") catch {{}};\n",
        ind, ind, ind
    ));
    if !args.is_empty() {
        for (ai, a) in args.iter().enumerate() {
            if ai > 0 {
                out.push_str(&format!("{}    __arr_w.writer.writeAll(\",\") catch {{}};\n", ind));
            }
            let pty = ev_decl
                .and_then(|ev| ev.params.get(ai))
                .map(|p| p.ty.clone())
                .unwrap_or_else(|| infer_expr_type(a, var_types, gen.spec));
            match pty {
                ValueType::Int => {
                    let v = emit_i64_expr(a, &ctx, gen.spec);
                    out.push_str(&format!(
                        "{}    __arr_w.writer.print(\"{{d}}\", .{{ {} }}) catch {{}};\n",
                        ind, v
                    ));
                }
                ValueType::Bool => {
                    let v = emit_bool_expr(a, &ctx, gen.spec);
                    out.push_str(&format!(
                        "{}    __arr_w.writer.writeAll(if ({}) \"true\" else \"false\") catch {{}};\n",
                        ind, v
                    ));
                }
                ValueType::State { .. } => {
                    let v = emit_state_expr(a, &ctx, gen.spec);
                    out.push_str(&format!(
                        "{}    writeJsonStr(&__arr_w.writer, ({}).asStr()) catch {{}};\n",
                        ind, v
                    ));
                }
                _ => {
                    let v = emit_str_id_expr(a, &ctx, gen.spec);
                    out.push_str(&format!(
                        "{}    writeJsonStr(&__arr_w.writer, {}) catch {{}};\n",
                        ind, v
                    ));
                }
            }
        }
    } else if let Some(ev) = ev_decl {
        for (ai, p) in ev.params.iter().enumerate() {
            if ai > 0 {
                out.push_str(&format!("{}    __arr_w.writer.writeAll(\",\") catch {{}};\n", ind));
            }
            emit_forwarded_json_elem(&p.name, &p.ty, var_types, &format!("{}    ", ind), out);
        }
    }
    out.push_str(&format!("{}    __arr_w.writer.writeAll(\"]\") catch {{}};\n", ind));
    if any_fail {
        emit_eval_err_check(mode, active_tx, &ee_name, &format!("{}    ", ind), out);
    }
    if any_ov {
        if let Some(tx) = active_tx {
            out.push_str(&format!(
                "{}    if ({}) {{ __tx_err = TxFail.Rule; break :{}; }}\n",
                ind, ov_name, tx.blk_label
            ));
        } else {
            out.push_str(&format!(
                "{}    if ({}) {};\n",
                ind,
                ov_name,
                emit_break_outcome(mode, "RuleViolation")
            ));
        }
    }
    out.push_str(&format!(
        "{}    const __ev_json = buildOutboxEnvelope(arena, __arr_w.written(), {}) catch \"{{}}\";\n",
        ind, tc_hdr_expr
    ));
    if let Some(tx) = active_tx {
        out.push_str(&format!(
            "{}    _ = __tx.query(arena, \"INSERT INTO \\\"outbox_events\\\" (\\\"event_name\\\", \\\"payload_json\\\") VALUES ($1, $2::jsonb)\", &.{{ {}, __ev_json }}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n\
             {}}}\n",
            ind,
            zig_str_lit(event_name),
            tx.blk_label,
            ind
        ));
    } else {
        let db_break = emit_break_outcome(mode, "ResourceUnavailable");
        let inner = format!("{}    ", ind);
        emit_acquire_op_conn("__sc", "__opt_sc", &db_break, &inner, out);
        out.push_str(&format!(
            "{}    _ = __sc.query(arena, \"INSERT INTO \\\"outbox_events\\\" (\\\"event_name\\\", \\\"payload_json\\\") VALUES ($1, $2::jsonb)\", &.{{ {}, __ev_json }}) catch {};\n\
             {}}}\n",
            ind,
            zig_str_lit(event_name),
            db_break,
            ind
        ));
    }
}

fn emit_forwarded_json_elem(
    param_name: &str,
    pty: &ValueType,
    var_types: &[BoundVar],
    ind: &str,
    out: &mut String,
) {
    let matched = var_types
        .iter()
        .rev()
        .find(|v| v.bspec_name == param_name && v.ty == *pty)
        .or_else(|| var_types.iter().rev().find(|v| v.ty == *pty));
    match (pty, matched) {
        (ValueType::Int, Some(bv)) => out.push_str(&format!(
            "{}__arr_w.writer.print(\"{{d}}\", .{{ {} }}) catch {{}};\n",
            ind, bv.zig_ident
        )),
        (ValueType::Int, None) => {
            out.push_str(&format!("{}__arr_w.writer.writeAll(\"0\") catch {{}};\n", ind))
        }
        (ValueType::Bool, Some(bv)) => out.push_str(&format!(
            "{}__arr_w.writer.writeAll(if ({}) \"true\" else \"false\") catch {{}};\n",
            ind, bv.zig_ident
        )),
        (ValueType::Bool, None) => {
            out.push_str(&format!("{}__arr_w.writer.writeAll(\"false\") catch {{}};\n", ind))
        }
        (ValueType::Resource { .. }, Some(bv)) => out.push_str(&format!(
            "{}writeJsonStr(&__arr_w.writer, {}.id) catch {{}};\n",
            ind, bv.zig_ident
        )),
        (ValueType::State { .. }, Some(bv)) => out.push_str(&format!(
            "{}writeJsonStr(&__arr_w.writer, {}.asStr()) catch {{}};\n",
            ind, bv.zig_ident
        )),
        (_, Some(bv)) => out.push_str(&format!(
            "{}writeJsonStr(&__arr_w.writer, {}) catch {{}};\n",
            ind, bv.zig_ident
        )),
        (_, None) => out.push_str(&format!(
            "{}__arr_w.writer.writeAll(\"\\\"\\\"\") catch {{}};\n",
            ind
        )),
    }
}

pub(super) fn emit_header_spawn(
    gen: &mut StmtGen,
    mode: &FlowMode,
    event_name: &str,
    var_types: &[BoundVar],
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) {
    emit_spawn_stmt(gen, mode, event_name, &[], var_types, active_tx, ind, out);
}

pub(super) fn emit_header_call(
    gen: &mut StmtGen,
    mode: &FlowMode,
    callee: &str,
    var_types: &[BoundVar],
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) {
    let call_id = gen.fresh_id();
    let cp = act_type_prefix(gen.spec, callee);
    let csn = act_fn_slug(gen.spec, callee);
    let callee_act = gen.spec.actions.iter().find(|a| a.name == callee);
    let is_be = callee_act.is_some_and(|a| a.best_effort);
    let (_, _, _, tc_ptr_expr) = flow_auth_exprs(mode);
    let caller_sys = caller_sys_zig_expr(gen.spec, mode);
    let call_args = emit_call_arg_bindings(
        gen,
        mode,
        callee_act,
        &[],
        false,
        var_types,
        active_tx,
        ind,
        out,
    );
    if is_be {
        out.push_str(&format!(
            "{}_ = self.httpCall_{}(arena, {}, {}{});\n",
            ind, csn, tc_ptr_expr, caller_sys, call_args
        ));
    } else {
        let rname = format!("__hcr_{}", call_id);
        out.push_str(&format!(
            "{}const {}: {}Result = self.httpCall_{}(arena, {}, {}{});\n\
             {}if ({}.outcome != .Ok) {{\n",
            ind, rname, cp, csn, tc_ptr_expr, caller_sys, call_args, ind, rname
        ));
        if let Some(tx) = active_tx {
            emit_tx_rollback_and_release(tx, true, &format!("{}    ", ind), out);
        }
        emit_zig_failure_dispatch(
            gen,
            mode,
            callee_act,
            &[],
            var_types,
            &rname,
            &format!("{}    ", ind),
            out,
        );
        out.push_str(&format!("{}}}\n", ind));
    }
}

/* ==================== 7. Call Arguments, Failure Dispatch & Safe Parallel Calls ==================== */

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_call_arg_bindings(
    gen: &mut StmtGen,
    mode: &FlowMode,
    callee: Option<&ActionDecl>,
    args: &[Expr],
    has_arg_list: bool,
    var_types: &[BoundVar],
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) -> String {
    let (caller_actor_expr, caller_is_system_expr, jwt_groups_expr, _) = flow_auth_exprs(mode);
    let tx_conn_expr = if active_tx.is_some() {
        "__tx"
    } else {
        "__pinned_conn"
    };
    let mut parts = Vec::new();

    if !args.is_empty() || has_arg_list {
        for (i, a) in args.iter().enumerate() {
            let pty = callee
                .and_then(|c| c.params.get(i))
                .map(|p| p.ty.clone())
                .unwrap_or_else(|| infer_expr_type(a, var_types, gen.spec));
            if let ValueType::Resource { ref name, .. } = pty {
                if let ExprKind::Ident { name: vname, .. } = &a.kind {
                    if let Some(bv) = var_types.iter().rev().find(|v| v.bspec_name == *vname) {
                        if bv.is_ptr {
                            parts.push(bv.zig_ident.clone());
                        } else {
                            parts.push(format!("&{}", bv.zig_ident));
                        }
                        continue;
                    }
                }
                if expr_can_fail(a, true) {
                    let id = gen.fresh_id();
                    let ee_name = format!("__ee_{}", id);
                    let avar = format!("__ca_res_{}", id);
                    let rp = res_type_ident(gen.spec, name);
                    out.push_str(&format!(
                        "{}var {}: ?TxFail = null;\n{}_ = .{{ &{} }};\n",
                        ind, ee_name, ind, ee_name
                    ));
                    let ctx = ExprCtx {
                        vars: var_types,
                        tx_conn_expr,
                        caller_actor_expr,
                        caller_is_system_expr,
                        jwt_groups_expr,
                        ov_var: None,
                        eval_err_var: Some(&ee_name),
                        use_zig_try: false,
                    };
                    let val_s = emit_typed_value_expr(a, &pty, &ctx, gen.spec);
                    out.push_str(&format!("{}const {}: {} = {};\n", ind, avar, rp, val_s));
                    emit_eval_err_check(mode, active_tx, &ee_name, ind, out);
                    parts.push(format!("&{}", avar));
                } else {
                    parts.push(zig_zero_param(gen.spec, &pty));
                }
            } else {
                let id = gen.fresh_id();
                let ov_name = format!("__ov_{}", id);
                let ee_name = format!("__ee_{}", id);
                let needs_ov = expr_needs_overflow_flag(a);
                let can_fail = expr_can_fail(a, false);
                if needs_ov {
                    out.push_str(&format!(
                        "{}var {}: bool = false;\n{}_ = .{{ &{} }};\n",
                        ind, ov_name, ind, ov_name
                    ));
                }
                if can_fail {
                    out.push_str(&format!(
                        "{}var {}: ?TxFail = null;\n{}_ = .{{ &{} }};\n",
                        ind, ee_name, ind, ee_name
                    ));
                }
                let ctx = ExprCtx {
                    vars: var_types,
                    tx_conn_expr,
                    caller_actor_expr,
                    caller_is_system_expr,
                    jwt_groups_expr,
                    ov_var: if needs_ov { Some(&ov_name) } else { None },
                    eval_err_var: if can_fail { Some(&ee_name) } else { None },
                    use_zig_try: false,
                };
                let val_s = emit_typed_value_expr(a, &pty, &ctx, gen.spec);
                if needs_ov || can_fail {
                    let avar = format!("__ca_{}", id);
                    out.push_str(&format!("{}const {} = {};\n", ind, avar, val_s));
                    if can_fail {
                        emit_eval_err_check(mode, active_tx, &ee_name, ind, out);
                    }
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
                    parts.push(avar);
                } else {
                    parts.push(val_s);
                }
            }
        }
    } else if let Some(c) = callee {
        for p in &c.params {
            let matched = var_types
                .iter()
                .rev()
                .find(|v| v.bspec_name == p.name && v.ty == p.ty)
                .or_else(|| var_types.iter().rev().find(|v| v.ty == p.ty));
            if let Some(bv) = matched {
                if matches!(p.ty, ValueType::Resource { .. }) && !bv.is_ptr {
                    parts.push(format!("&{}", bv.zig_ident));
                } else {
                    parts.push(bv.zig_ident.clone());
                }
            } else {
                parts.push(zig_zero_param(gen.spec, &p.ty));
            }
        }
    }

    if parts.is_empty() {
        String::new()
    } else {
        format!(", {}", parts.join(", "))
    }
}

pub(super) fn emit_zig_failure_dispatch(
    gen: &mut StmtGen,
    mode: &FlowMode,
    callee_act: Option<&ActionDecl>,
    call_handlers: &[CallHandler],
    var_types: &[BoundVar],
    res_ident: &str,
    ind: &str,
    out: &mut String,
) {
    let FlowMode::Action {
        act,
        ap,
        ret_ty,
        branches,
        in_comp,
        ..
    } = mode
    else {
        out.push_str(&format!("{}break :__body_blk false;\n", ind));
        return;
    };

    let res_unavail_m = outcome_enum_member(act, "ResourceUnavailable");
    let mut matched: Vec<(&ErrorCategory, Option<&CallHandler>, Option<&Branch>)> = Vec::new();
    let mut seen_cats: HashSet<String> = HashSet::new();
    if let Some(ca) = callee_act {
        for cbr in &ca.branches {
            if !matches!(
                cbr.category,
                ErrorCategory::Timeout
                    | ErrorCategory::ResourceUnavailable
                    | ErrorCategory::Fault(_)
            ) {
                continue;
            }
            if !seen_cats.insert(cbr.category.as_str().to_string()) {
                continue;
            }
            let ch = call_handlers.iter().find(|h| h.category == cbr.category);
            let br = branches.iter().find(|b| b.category == cbr.category);
            if ch.is_some() || br.is_some() {
                matched.push((&cbr.category, ch, br));
            }
        }
    }

    if matched.is_empty() {
        out.push_str(&format!(
            "{}break :__body_blk .{{ .outcome = .{} }};\n",
            ind, res_unavail_m
        ));
        return;
    }

    out.push_str(&format!("{}switch ({}.outcome) {{\n", ind, res_ident));
    for (cat, call_h, caller_br) in matched {
        let callee_cat_m = callee_act
            .map(|ca| outcome_enum_member(ca, cat.as_str()))
            .unwrap_or_else(|| outcome_enum_member(act, cat.as_str()));
        let caller_cat_m = if caller_br.is_some() {
            outcome_enum_member(act, cat.as_str())
        } else {
            res_unavail_m.clone()
        };
        out.push_str(&format!("{}    .{} => {{\n", ind, callee_cat_m));
        let mut branch_terminates = false;
        if !*in_comp {
            let comp_mode = FlowMode::Action {
                act,
                ap,
                ret_ty: *ret_ty,
                branches,
                in_comp: true,
                current_branch: caller_br,
                header_only_calls: &[],
            };
            let mut cv = var_types.to_vec();
            let body_stmts: &[Stmt] = if let Some(ch) = call_h {
                &ch.body
            } else if let Some(br) = caller_br {
                &br.body
            } else {
                &[]
            };
            if !body_stmts.is_empty() {
                branch_terminates = stmts_always_terminate(body_stmts);
                emit_zig_stmts(
                    gen,
                    &comp_mode,
                    body_stmts,
                    &mut cv,
                    None,
                    None,
                    &format!("{}        ", ind),
                    out,
                );
            }
            if !branch_terminates {
                if let Some(br) = caller_br {
                    let mut br_body_spawns = HashSet::new();
                    collect_body_spawns(body_stmts, &mut br_body_spawns);
                    for sp in &br.spawns {
                        if !br_body_spawns.contains(sp) {
                            emit_header_spawn(
                                gen,
                                &comp_mode,
                                sp,
                                &cv,
                                None,
                                &format!("{}        ", ind),
                                out,
                            );
                        }
                    }
                }
            }
        }
        if !branch_terminates {
            out.push_str(&format!(
                "{}        break :__body_blk .{{ .outcome = .{} }};\n",
                ind, caller_cat_m
            ));
        }
        out.push_str(&format!("{}    }},\n", ind));
    }
    out.push_str(&format!(
        "{}    else => break :__body_blk .{{ .outcome = .{} }},\n{}}}\n",
        ind, res_unavail_m, ind
    ));
}

fn build_zig_param_decls(spec: &Spec, callee: Option<&ActionDecl>) -> String {
    let mut s = String::new();
    if let Some(c) = callee {
        for (i, p) in c.params.iter().enumerate() {
            s.push_str(&format!(", a{}: {}", i, zig_param_type(spec, &p.ty, false)));
        }
    }
    s
}

fn build_zig_param_fwds(callee: Option<&ActionDecl>) -> String {
    let mut s = String::new();
    if let Some(c) = callee {
        for i in 0..c.params.len() {
            s.push_str(&format!(", a{}", i));
        }
    }
    s
}

/// Emits a batch of independent calls using `self.io.concurrent`, giving EACH fiber its own
/// isolated `ArenaAllocator` (`rt.gpa`-backed) and cloning any returned string/Resource onto
/// the caller's `arena` after `await` before freeing the task arena!
pub(super) fn emit_zig_parallel_batch(
    gen: &mut StmtGen,
    mode: &FlowMode,
    batch: &[Stmt],
    var_types: &mut Vec<BoundVar>,
    tc_ptr_expr: &str,
    ind: &str,
    out: &mut String,
) {
    let batch_id = gen.fresh_id();
    let caller_sys = caller_sys_zig_expr(gen.spec, mode);
    let mut prepared_args: Vec<String> = Vec::with_capacity(batch.len());

    // 1. Evaluate all call argument expressions on the caller fiber first (no shared arena races!)
    for st in batch {
        let (callee, args, has_arg_list) = match &st.kind {
            StmtKind::Call {
                callee,
                args,
                has_arg_list,
                ..
            }
            | StmtKind::LetCall {
                callee,
                args,
                has_arg_list,
                ..
            } => (callee, args, *has_arg_list),
            _ => unreachable!(),
        };
        let callee_act = gen.spec.actions.iter().find(|a| a.name == *callee);
        let call_args = emit_call_arg_bindings(
            gen,
            mode,
            callee_act,
            args,
            has_arg_list,
            var_types,
            None,
            ind,
            out,
        );
        prepared_args.push(call_args);
    }

    // 2. Launch each independent call concurrently with its own `ArenaAllocator.init(rt.gpa)`
    for (bi, st) in batch.iter().enumerate() {
        let (callee, retries) = match &st.kind {
            StmtKind::Call {
                callee, retries, ..
            }
            | StmtKind::LetCall {
                callee, retries, ..
            } => (callee, *retries),
            _ => unreachable!(),
        };
        let cp = act_type_prefix(gen.spec, callee);
        let csn = act_fn_slug(gen.spec, callee);
        let callee_act = gen.spec.actions.iter().find(|a| a.name == *callee);
        let task_ty = format!("__TaskOut_{}_{}", batch_id, bi);
        out.push_str(&format!(
            "{}const {} = struct {{ res: {}Result, task_arena: std.heap.ArenaAllocator }};\n\
             {}var __fut_{}_{} = self.io.concurrent(struct {{\n\
             {}    fn run(rt: *Runtime, tr: *const TraceCtx, csys: []const u8{params_decl}) {} {{\n\
             {}        var task_arena = std.heap.ArenaAllocator.init(rt.gpa);\n\
             {}        const ar = task_arena.allocator();\n\
             {}        var last: {}Result = .{{ .outcome = .Ok }};\n\
             {}        for (0..{}) |_| {{\n\
             {}            last = rt.httpCall_{}(ar, tr, csys{params_fwd});\n\
             {}            if (last.outcome == .Ok) break;\n\
             {}        }}\n\
             {}        return .{{ .res = last, .task_arena = task_arena }};\n\
             {}    }}\n\
             {}}}.run, .{{ self, {}, {}{} }}) catch null;\n",
            ind,
            task_ty,
            cp,
            ind,
            batch_id,
            bi,
            ind,
            task_ty,
            ind,
            ind,
            ind,
            cp,
            ind,
            retries + 1,
            ind,
            csn,
            ind,
            ind,
            ind,
            ind,
            ind,
            tc_ptr_expr,
            caller_sys,
            prepared_args[bi],
            params_decl = build_zig_param_decls(gen.spec, callee_act),
            params_fwd = build_zig_param_fwds(callee_act),
        ));
    }

    // 3. Await all futures, clone result values onto caller `arena`, and `deinit()` each `task_arena`!
    for (bi, st) in batch.iter().enumerate() {
        let callee = match &st.kind {
            StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => callee,
            _ => unreachable!(),
        };
        let cp = act_type_prefix(gen.spec, callee);
        let csn = act_fn_slug(gen.spec, callee);
        let callee_act = gen.spec.actions.iter().find(|a| a.name == *callee);
        let ret_clone_expr = match callee_act.and_then(|a| a.return_type.as_ref()) {
            None => "__tout.res".to_string(),
            Some(ValueType::Int | ValueType::Bool | ValueType::State { .. }) => {
                "__tout.res".to_string()
            }
            Some(ValueType::Resource { name, .. }) => {
                let rp = res_type_ident(gen.spec, name);
                format!(
                    "if (__tout.res.value) |__rv| {}Result{{ .outcome = __tout.res.outcome, .value = {}.cloneToArena(arena, __rv) }} else {}Result{{ .outcome = __tout.res.outcome, .value = null }}",
                    cp, rp, cp
                )
            }
            Some(_) => format!(
                "if (__tout.res.value) |__sv| {}Result{{ .outcome = __tout.res.outcome, .value = arena.dupe(u8, __sv) catch \"\" }} else {}Result{{ .outcome = __tout.res.outcome, .value = null }}",
                cp, cp
            ),
        };
        out.push_str(&format!(
            "{}const __pr_{}_{}: {}Result = if (__fut_{}_{}) |*__f| blk_p_{}_{}: {{\n\
             {}    var __tout = __f.await(self.io);\n\
             {}    defer __tout.task_arena.deinit();\n\
             {}    break :blk_p_{}_{} {};\n\
             {}}} else self.httpCall_{}(arena, {}, {}{});\n",
            ind,
            batch_id,
            bi,
            cp,
            batch_id,
            bi,
            batch_id,
            bi,
            ind,
            ind,
            ind,
            batch_id,
            bi,
            ret_clone_expr,
            ind,
            csn,
            tc_ptr_expr,
            caller_sys,
            prepared_args[bi]
        ));
    }

    // 4. Check failures and bind `LetCall` variables in order
    for (bi, st) in batch.iter().enumerate() {
        let rname = format!("__pr_{}_{}", batch_id, bi);
        match &st.kind {
            StmtKind::LetCall {
                var_name,
                callee,
                best_effort,
                handlers,
                ..
            } => {
                let callee_act = gen.spec.actions.iter().find(|a| a.name == *callee);
                let c_ret = callee_act
                    .and_then(|a| a.return_type.clone())
                    .unwrap_or(ValueType::Int);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                if !is_be {
                    out.push_str(&format!("{}if ({}.outcome != .Ok) {{\n", ind, rname));
                    emit_zig_failure_dispatch(
                        gen,
                        mode,
                        callee_act,
                        handlers,
                        var_types,
                        &rname,
                        &format!("{}    ", ind),
                        out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
                let vid = gen.fresh_id();
                let rvar = format!("v_{}_{}", vid, to_snake_raw(var_name));
                out.push_str(&format!(
                    "{}var {}: {} = {}.value orelse {};\n{}_ = .{{ &{} }};\n",
                    ind,
                    rvar,
                    zig_value_type(gen.spec, &c_ret, true),
                    rname,
                    zig_zero_expr(gen.spec, &c_ret, true),
                    ind,
                    rvar
                ));
                var_types.push(BoundVar {
                    bspec_name: var_name.clone(),
                    zig_ident: rvar,
                    ty: c_ret,
                    is_ptr: false,
                });
            }
            StmtKind::Call {
                callee,
                best_effort,
                handlers,
                ..
            } => {
                let callee_act = gen.spec.actions.iter().find(|a| a.name == *callee);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                if is_be {
                    out.push_str(&format!("{}_ = .{{ &{} }};\n", ind, rname));
                } else {
                    out.push_str(&format!("{}if ({}.outcome != .Ok) {{\n", ind, rname));
                    emit_zig_failure_dispatch(
                        gen,
                        mode,
                        callee_act,
                        handlers,
                        var_types,
                        &rname,
                        &format!("{}    ", ind),
                        out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
            }
            _ => {}
        }
    }
}
