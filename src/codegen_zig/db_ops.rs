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
    // 1. Canonical table-order LOCK TABLE for resource-level locks
    let mut table_locks: BTreeMap<String, String> = BTreeMap::new();
    // 2. Group row-level locks by canonical SQL table name so multi-row locks on the same table
    //    are sorted ascending by primary key `.id` and deduplicated!
    let mut row_locks: BTreeMap<String, (String, Vec<BoundVar>)> = BTreeMap::new();

    for l in locks {
        if let Some(bv) = var_types.iter().rev().find(|v| v.bspec_name == *l) {
            if let ValueType::Resource { name: rname, .. } = &bv.ty {
                let key = sql_raw_ident(rname);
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
            table_locks.insert(sql_raw_ident(&res.name), sql_zig_quote(&res.name));
        }
    }

    for (_raw, tbl_quoted) in table_locks {
        out.push_str(&format!(
            "{}__tx.simpleQuery(\"LOCK TABLE {} IN SHARE ROW EXCLUSIVE MODE\") catch {{ __tx_err = TxFail.Db; break :{}; }};\n",
            ind, tbl_quoted, tx.blk_label
        ));
    }

    for (_raw, (rname, bvs)) in row_locks {
        let tbl = sql_zig_quote(&rname);
        let rp = res_type_ident(gen.spec, &rname);
        if bvs.len() == 1 {
            let bv = &bvs[0];
            let deref = if bv.is_ptr { ".*" } else { "" };
            out.push_str(&format!(
                "{}{{\n\
                 {}    const __lr = __tx.query(arena, \"SELECT * FROM {} WHERE \\\"id\\\" = $1 FOR UPDATE\", &.{{ {}.id }}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n\
                 {}    if (__lr.rows.len > 0) {}{} = {}.fromRow(__lr.rows[0]);\n\
                 {}}}\n",
                ind, ind, tbl, bv.zig_ident, tx.blk_label, ind, bv.zig_ident, deref, rp, ind
            ));
        } else {
            // Multiple row variables of the same table: sort IDs ascending by `std.mem.order(u8, ...)`
            // before `SELECT ... FOR UPDATE`, deduplicate equal IDs, and reload all matching variables!
            let id_exprs: Vec<String> = bvs.iter().map(|bv| format!("{}.id", bv.zig_ident)).collect();
            out.push_str(&format!(
                "{}{{\n\
                 {}    var __lock_ids = [_][]const u8{{ {} }};\n\
                 {}    var __li: usize = 1;\n\
                 {}    while (__li < __lock_ids.len) : (__li += 1) {{\n\
                 {}        const __lk = __lock_ids[__li];\n\
                 {}        var __lj: usize = __li;\n\
                 {}        while (__lj > 0 and std.mem.order(u8, __lock_ids[__lj - 1], __lk) == .gt) : (__lj -= 1) {{\n\
                 {}            __lock_ids[__lj] = __lock_ids[__lj - 1];\n\
                 {}        }}\n\
                 {}        __lock_ids[__lj] = __lk;\n\
                 {}    }}\n\
                 {}    for (__lock_ids, 0..) |__lid, __lidx| {{\n\
                 {}        if (__lidx > 0 and std.mem.eql(u8, __lid, __lock_ids[__lidx - 1])) continue;\n\
                 {}        const __lr = __tx.query(arena, \"SELECT * FROM {} WHERE \\\"id\\\" = $1 FOR UPDATE\", &.{{ __lid }}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n\
                 {}        if (__lr.rows.len > 0) {{\n\
                 {}            const __loaded = {}.fromRow(__lr.rows[0]);\n",
                ind,
                ind,
                id_exprs.join(", "),
                ind,
                ind,
                ind,
                ind,
                ind,
                ind,
                ind,
                ind,
                ind,
                ind,
                ind,
                ind,
                tbl,
                tx.blk_label,
                ind,
                ind,
                rp
            ));
            for bv in &bvs {
                let deref = if bv.is_ptr { ".*" } else { "" };
                out.push_str(&format!(
                    "{}            if (std.mem.eql(u8, {}.id, __lid)) {}{} = __loaded;\n",
                    ind, bv.zig_ident, bv.zig_ident, deref
                ));
            }
            out.push_str(&format!("{}        }}\n{}    }}\n{}}}\n", ind, ind, ind));
        }
    }
}

pub(super) fn emit_tx_commit_validation(gen: &StmtGen, tx: &ActiveTx, ind: &str, out: &mut String) {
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
        out.push_str(&format!(
            "{}if (!self.validateDbRules(arena, __tx)) {{ __tx_err = TxFail.Rule; break :{}; }}\n",
            ind, tx.blk_label
        ));
    }
}

/* ==================== 6. SQL Save, Insert, Query & Outbox Spawn ==================== */

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_zig_pg_save(
    gen: &StmtGen,
    mode: &FlowMode,
    ri: usize,
    rvar: &str,
    is_ptr: bool,
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) {
    let r = &gen.spec.resources[ri];
    let tbl = sql_zig_quote(&r.name);
    let mut set_clauses = Vec::new();
    let mut params = Vec::new();
    let mut idx = 1usize;

    if !r.states.is_empty() {
        set_clauses.push(format!("\\\"state\\\" = ${}", idx));
        params.push(format!("{}.state.asStr()", rvar));
        idx += 1;
    }
    for f in resource_user_fields(r) {
        set_clauses.push(format!("{} = ${}", sql_zig_quote(&f.name), idx));
        let zf = zig_struct_field(&f.name);
        let p = match &f.ty {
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
        // Inside `tx`: persist SQL UPDATE so in-tx queries see updated columns, and record in
        // `__tx_dirty_<ri>` so `validate()` runs at transaction commit (not mid-multi-field update!).
        out.push_str(&format!(
            "{}{{\n\
             {}    const __ur = __tx.query(arena, \"UPDATE {} SET {} WHERE \\\"id\\\" = ${} AND \\\"version\\\" = ${}\", &.{{ {} }}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n\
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
            tx.blk_label,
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
        // Outside `tx`: inline single-statement commit — validate BEFORE committing to DB!
        let rule_break = emit_break_outcome(mode, "RuleViolation");
        let db_break = emit_break_outcome(mode, "ResourceUnavailable");
        let conflict_break = emit_break_outcome(mode, "ConcurrencyConflict");
        out.push_str(&format!(
            "{}if (!{}.validate()) {};\n\
             {}{{\n\
             {}    const __sc = self.pg_pool.acquire() catch {};\n\
             {}    defer self.pg_pool.release(__sc);\n\
             {}    const __ur = __sc.query(arena, \"UPDATE {} SET {} WHERE \\\"id\\\" = ${} AND \\\"version\\\" = ${}\", &.{{ {} }}) catch {};\n\
             {}    if (__ur.rows_affected == 0) {};\n\
             {}    {}.version += 1;\n\
             {}}}\n",
            ind,
            rvar,
            rule_break,
            ind,
            ind,
            db_break,
            ind,
            ind,
            tbl,
            set_clauses.join(", "),
            id_p,
            ver_p,
            params.join(", "),
            db_break,
            ind,
            conflict_break,
            ind,
            rvar,
            ind
        ));
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_zig_pg_insert(
    gen: &StmtGen,
    mode: &FlowMode,
    ri: usize,
    rvar: &str,
    is_upsert: bool,
    active_tx: Option<&ActiveTx>,
    ind: &str,
    out: &mut String,
) {
    let r = &gen.spec.resources[ri];
    let tbl = sql_zig_quote(&r.name);
    let rp = res_type_ident(gen.spec, &r.name);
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
    for f in resource_user_fields(r) {
        cols.push(sql_zig_quote(&f.name));
        vals.push(format!("${}", idx));
        let zf = zig_struct_field(&f.name);
        let p = match &f.ty {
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
            .find(|ix| ix.is_unique)
            .map(|ix| {
                ix.columns
                    .iter()
                    .map(|c| sql_zig_quote(c))
                    .collect::<Vec<_>>()
                    .join(", ")
            })
            .unwrap_or_else(|| "\\\"id\\\"".to_string());
        let mut excl = Vec::new();
        if !r.states.is_empty() {
            excl.push("\\\"state\\\" = EXCLUDED.\\\"state\\\"".to_string());
        }
        for f in resource_user_fields(r) {
            let c = sql_zig_quote(&f.name);
            excl.push(format!("{} = EXCLUDED.{}", c, c));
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
             {}    const __ir = __tx.query(arena, \"{}\", &.{{ {} }}) catch {{ __tx_err = TxFail.Db; break :{}; }};\n\
             {}    if (__ir.rows.len > 0) {} = {}.fromRow(__ir.rows[0]);\n\
             {}    __tx_dirty_{}.put(arena, {}.id, {}) catch {{ __tx_err = TxFail.OutOfMemory; break :{}; }};\n\
             {}}}\n",
            ind,
            ind,
            sql,
            params.join(", "),
            tx.blk_label,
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
        out.push_str(&format!(
            "{}if (!{}.validate()) {};\n\
             {}{{\n\
             {}    const __ic = self.pg_pool.acquire() catch {};\n\
             {}    defer self.pg_pool.release(__ic);\n\
             {}    const __ir = __ic.query(arena, \"{}\", &.{{ {} }}) catch {};\n\
             {}    if (__ir.rows.len > 0) {} = {}.fromRow(__ir.rows[0]);\n\
             {}}}\n",
            ind,
            rvar,
            rule_break,
            ind,
            ind,
            db_break,
            ind,
            ind,
            sql,
            params.join(", "),
            db_break,
            ind,
            rvar,
            rp,
            ind
        ));
    }
}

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
    let tbl = sql_zig_quote(res_name);
    let ri_opt = gen.spec.resources.iter().position(|r| r.name == res_name);
    let res = ri_opt.map(|ri| &gen.spec.resources[ri]);
    let mut where_parts = Vec::new();
    let mut params = Vec::new();
    let mut p_idx = 1usize;

    let (caller_actor_expr, jwt_groups_expr) = match mode {
        FlowMode::Action { .. } => ("actor", "jwt_groups"),
        FlowMode::Event { .. } => ("\"\"", "&.{}"),
    };
    let tx_conn_expr = if active_tx.is_some() { "__tx" } else { "null" };

    for (i, col) in filter_cols.iter().enumerate() {
        if let Some(expr) = filter_values.get(i).and_then(|o| o.as_ref()) {
            let id = gen.fresh_id();
            let ov_name = format!("__ov_{}", id);
            let needs_ov = expr_needs_overflow_flag(expr);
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

            if col == "state" {
                if let (Some(r), ExprKind::Ident { state_val_idx: Some(si), .. }) = (res, &expr.kind) {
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
                where_parts.push(format!("\\\"state\\\" = ${}", p_idx));
                params.push(format!("({}).asStr()", st_expr));
                p_idx += 1;
            } else {
                let p_val = emit_str_id_expr(expr, &ctx, gen.spec);
                let p_var = format!("__qp_{}", id);
                out.push_str(&format!("{}const {}: []const u8 = {};\n", ind, p_var, p_val));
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
                where_parts.push(format!("{} = ${}", sql_zig_quote(col), p_idx));
                params.push(p_var);
                p_idx += 1;
            }
        } else if let Some(bv) = var_types.iter().rev().find(|v| v.bspec_name == *col) {
            // Bare `by(col)` where a same-named variable of compatible type is in scope
            let col_ty = if col == "state" {
                ri_opt.map(|ri| ValueType::State { res_idx: ri })
            } else if col == "id" {
                Some(ValueType::Key)
            } else {
                res.and_then(|r| r.fields.iter().find(|f| f.name == *col).map(|f| f.ty.clone()))
            };
            if col_ty.as_ref().is_some_and(|ct| *ct == bv.ty) {
                let ctx = ExprCtx {
                    vars: var_types,
                    tx_conn_expr,
                    caller_actor_expr,
                    jwt_groups_expr,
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
                where_parts.push(format!("{} = ${}", sql_zig_quote(col), p_idx));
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
        out.push_str(&format!(
            "{}{{\n\
             {}    const __qc = self.pg_pool.acquire() catch {};\n\
             {}    defer self.pg_pool.release(__qc);\n\
             {}    const __qr = __qc.query(arena, \"{}\", &.{{ {} }}) catch {};\n\
             {}    if (__qr.rows.len == 0) {};\n\
             {}    {} = {}.fromRow(__qr.rows[0]);\n\
             {}}}\n",
            ind,
            ind,
            db_break,
            ind,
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
        out.push_str(&format!(
            "{}const {}: []{} = blk_{}: {{\n\
             {}    const __qc = self.pg_pool.acquire() catch {};\n\
             {}    defer self.pg_pool.release(__qc);\n\
             {}    const __qr = __qc.query(arena, \"{}\", &.{{ {} }}) catch {};\n\
             {}    const __items = arena.alloc({}, __qr.rows.len) catch {};\n\
             {}    for (__qr.rows, 0..) |__r, __ri| __items[__ri] = {}.fromRow(__r);\n\
             {}    break :blk_{} __items;\n\
             {}}};\n",
            ind,
            dest_var,
            rp,
            dest_var,
            ind,
            db_break,
            ind,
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
    let (caller_actor_expr, jwt_groups_expr, tc_hdr_expr) = match mode {
        FlowMode::Action { .. } => ("actor", "jwt_groups", "tc.headerStr()"),
        FlowMode::Event { .. } => ("\"\"", "&.{}", "tc.headerStr()"),
    };
    let tx_conn_expr = if active_tx.is_some() { "__tx" } else { "null" };
    let ev_decl = gen.spec.events.iter().find(|e| e.name == event_name);

    let id = gen.fresh_id();
    let ov_name = format!("__ov_{}", id);
    let any_ov = args.iter().any(expr_needs_overflow_flag);
    if any_ov {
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
        ov_var: if any_ov { Some(&ov_name) } else { None },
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
        // Bare `spawn EventName` shorthand: forward matching typed variables from scope (or defaults)
        for (ai, p) in ev.params.iter().enumerate() {
            if ai > 0 {
                out.push_str(&format!("{}    __arr_w.writer.writeAll(\",\") catch {{}};\n", ind));
            }
            emit_forwarded_json_elem(&p._name, &p.ty, var_types, &format!("{}    ", ind), out);
        }
    }
    out.push_str(&format!("{}    __arr_w.writer.writeAll(\"]\") catch {{}};\n", ind));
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
        out.push_str(&format!(
            "{}    const __sc = self.pg_pool.acquire() catch {};\n\
             {}    defer self.pg_pool.release(__sc);\n\
             {}    _ = __sc.query(arena, \"INSERT INTO \\\"outbox_events\\\" (\\\"event_name\\\", \\\"payload_json\\\") VALUES ($1, $2::jsonb)\", &.{{ {}, __ev_json }}) catch {};\n\
             {}}}\n",
            ind,
            db_break,
            ind,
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
    let csn = fn_slug(callee);
    let callee_act = gen.spec.actions.iter().find(|a| a.name == callee);
    let is_be = callee_act.is_some_and(|a| a.best_effort);
    let tc_ptr_expr = match mode {
        FlowMode::Action { .. } => "tc",
        FlowMode::Event { .. } => "&tc",
    };
    let call_args =
        emit_call_arg_bindings(gen, mode, callee_act, &[], false, var_types, active_tx, ind, out);
    if is_be {
        out.push_str(&format!(
            "{}_ = self.httpCall_{}(arena, {}{});\n",
            ind, csn, tc_ptr_expr, call_args
        ));
    } else {
        let rname = format!("__hcr_{}", call_id);
        out.push_str(&format!(
            "{}const {}: {}Result = self.httpCall_{}(arena, {}{});\n\
             {}if ({}.outcome != .Ok) {{\n",
            ind, rname, cp, csn, tc_ptr_expr, call_args, ind, rname
        ));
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
    let (caller_actor_expr, jwt_groups_expr) = match mode {
        FlowMode::Action { .. } => ("actor", "jwt_groups"),
        FlowMode::Event { .. } => ("\"\"", "&.{}"),
    };
    let tx_conn_expr = if active_tx.is_some() { "__tx" } else { "null" };
    let mut parts = Vec::new();

    if !args.is_empty() || has_arg_list {
        for (i, a) in args.iter().enumerate() {
            let pty = callee
                .and_then(|c| c.params.get(i))
                .map(|p| p.ty.clone())
                .unwrap_or_else(|| infer_expr_type(a, var_types, gen.spec));
            if matches!(pty, ValueType::Resource { .. }) {
                if let ExprKind::Ident { name, .. } = &a.kind {
                    if let Some(bv) = var_types.iter().rev().find(|v| v.bspec_name == *name) {
                        if bv.is_ptr {
                            parts.push(bv.zig_ident.clone());
                        } else {
                            parts.push(format!("&{}", bv.zig_ident));
                        }
                        continue;
                    }
                }
                parts.push(zig_zero_param(gen.spec, &pty));
            } else {
                let id = gen.fresh_id();
                let ov_name = format!("__ov_{}", id);
                let needs_ov = matches!(pty, ValueType::Int)
                    && !matches!(a.kind, ExprKind::IntLit(_) | ExprKind::Ident { .. } | ExprKind::Field { .. });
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
                let val_s = emit_typed_value_expr(a, &pty, &ctx, gen.spec);
                if needs_ov {
                    let avar = format!("__ca_{}", id);
                    out.push_str(&format!("{}const {} = {};\n", ind, avar, val_s));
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
                    parts.push(avar);
                } else {
                    parts.push(val_s);
                }
            }
        }
    } else if let Some(c) = callee {
        // Bare `call Sys.Action` shorthand: forward matching variables from scope by name+type or type!
        for p in &c.params {
            let matched = var_types
                .iter()
                .rev()
                .find(|v| v.bspec_name == p._name && v.ty == p.ty)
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
    } = mode
    else {
        out.push_str(&format!("{}break :__body_blk false;\n", ind));
        return;
    };

    let mut matched: Vec<(&ErrorCategory, &Branch)> = Vec::new();
    let mut seen_cats: HashSet<String> = HashSet::new();
    if let Some(ca) = callee_act {
        for cbr in &ca.branches {
            if !matches!(
                cbr.category,
                ErrorCategory::Timeout | ErrorCategory::ResourceUnavailable | ErrorCategory::Fault(_)
            ) {
                continue;
            }
            if !seen_cats.insert(cbr.category.as_str().to_string()) {
                continue;
            }
            if let Some(caller_br) = branches.iter().find(|b| b.category == cbr.category) {
                matched.push((&cbr.category, caller_br));
            }
        }
    }

    if matched.is_empty() {
        out.push_str(&format!(
            "{}break :__body_blk .{{ .outcome = .ResourceUnavailable }};\n",
            ind
        ));
        return;
    }

    out.push_str(&format!("{}switch ({}.outcome) {{\n", ind, res_ident));
    for (cat, caller_br) in matched {
        let cat_m = zig_enum_member(cat.as_str());
        out.push_str(&format!("{}    .{} => {{\n", ind, cat_m));
        if !*in_comp {
            let comp_mode = FlowMode::Action {
                act,
                ap,
                ret_ty: *ret_ty,
                branches,
                in_comp: true,
            };
            let mut cv = var_types.to_vec();
            if !caller_br.body.is_empty() {
                emit_zig_stmts(
                    gen,
                    &comp_mode,
                    &caller_br.body,
                    &mut cv,
                    None,
                    None,
                    &format!("{}        ", ind),
                    out,
                );
            }
            let mut br_body_spawns = HashSet::new();
            collect_body_spawns(&caller_br.body, &mut br_body_spawns);
            for sp in &caller_br.spawns {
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
        out.push_str(&format!(
            "{}        break :__body_blk .{{ .outcome = .{} }};\n{}    }},\n",
            ind, cat_m, ind
        ));
    }
    out.push_str(&format!(
        "{}    else => break :__body_blk .{{ .outcome = .ResourceUnavailable }},\n{}}}\n",
        ind, ind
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
        let csn = fn_slug(callee);
        let callee_act = gen.spec.actions.iter().find(|a| a.name == *callee);
        let task_ty = format!("__TaskOut_{}_{}", batch_id, bi);
        out.push_str(&format!(
            "{}const {} = struct {{ res: {}Result, task_arena: std.heap.ArenaAllocator }};\n\
             {}var __fut_{}_{} = self.io.concurrent(struct {{\n\
             {}    fn run(rt: *Runtime, tr: *const TraceCtx{params_decl}) {} {{\n\
             {}        var task_arena = std.heap.ArenaAllocator.init(rt.gpa);\n\
             {}        const ar = task_arena.allocator();\n\
             {}        var last: {}Result = .{{ .outcome = .Ok }};\n\
             {}        for (0..{}) |_| {{\n\
             {}            last = rt.httpCall_{}(ar, tr{params_fwd});\n\
             {}            if (last.outcome == .Ok) break;\n\
             {}        }}\n\
             {}        return .{{ .res = last, .task_arena = task_arena }};\n\
             {}    }}\n\
             {}}}.run, .{{ self, {}{} }}) catch null;\n",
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
        let csn = fn_slug(callee);
        let callee_act = gen.spec.actions.iter().find(|a| a.name == *callee);
        let ret_clone_expr = match callee_act.and_then(|a| a.return_type.as_ref()) {
            None => "__tout.res".to_string(),
            Some(ValueType::Int | ValueType::Bool | ValueType::State { .. }) => "__tout.res".to_string(),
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
             {}}} else self.httpCall_{}(arena, {}{});\n",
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
