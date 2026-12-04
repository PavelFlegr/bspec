//! 3-stage zero-downtime PostgreSQL migration generator (`Expand -> Backfill -> Contract`).

use std::collections::HashSet;

use crate::ast::*;
use crate::codegen_zig::naming::{
    cap_pg_ident, idx_sql_name, rel_sql_table, res_col_sql_raw, res_sql_table,
    resolve_resource_fields, state_check_sql_name, ResolvedField,
};

pub struct MigrationPlan {
    pub expand_sql: String,
    pub backfill_sql: String,
    pub contract_sql: String,
    pub expand_ops: usize,
    pub backfill_ops: usize,
    pub contract_ops: usize,
}

/// Always double-quotes a PostgreSQL identifier so reserved words (`order`, `user`, `group`,
/// `limit`, `check`, `window`, ...) never cause syntax errors.
pub(crate) fn pg_quote_ident(raw: &str) -> String {
    format!("\"{}\"", raw.replace('"', "\"\""))
}

fn pg_quote_literal(val: &str) -> String {
    format!("'{}'", val.replace('\'', "''"))
}

fn sql_col_type_only(ty: &ValueType) -> &'static str {
    match ty {
        ValueType::Int => "BIGINT",
        ValueType::Bool => "BOOLEAN",
        _ => "TEXT",
    }
}

fn sql_default_literal(ty: &ValueType) -> &'static str {
    match ty {
        ValueType::Int => "0",
        ValueType::Bool => "FALSE",
        _ => "''",
    }
}

/// Matches `codegen_zig/schema.rs` column definitions across all types, including `ref` columns
/// (`TEXT NOT NULL DEFAULT ''`) so omitted `create` reference fields (`''`) never fail non-null
/// foreign-key checks and existing rows are never corrupted by arbitrary `LIMIT 1` backfills.
fn sql_col_def(ty: &ValueType) -> String {
    format!("{} NOT NULL DEFAULT {}", sql_col_type_only(ty), sql_default_literal(ty))
}

/// Orders `resources` so referenced targets come before referencing resources (`Customer`
/// before `Order` when `Order` has `ref Customer`). Preserves declaration order when
/// unconstrained; cycles break deterministically.
fn topo_sort_resources<'a>(spec: &Spec, resources: &'a [&'a ResourceDecl]) -> Vec<&'a ResourceDecl> {
    let n = resources.len();
    let tbl_names: Vec<String> = resources.iter().map(|r| res_sql_table(spec, &r.name)).collect();
    let mut visited = vec![0u8; n]; // 0 = unvisited, 1 = visiting, 2 = done
    let mut order = Vec::with_capacity(n);

    fn dfs<'a>(
        idx: usize,
        spec: &Spec,
        resources: &'a [&'a ResourceDecl],
        tbl_names: &[String],
        visited: &mut [u8],
        order: &mut Vec<&'a ResourceDecl>,
    ) {
        visited[idx] = 1;
        for f in &resources[idx].fields {
            if let ValueType::Resource { name: target_name, .. } = &f.ty {
                let target_sql = res_sql_table(spec, target_name);
                if let Some(dep_idx) = tbl_names.iter().position(|t| *t == target_sql) {
                    if dep_idx != idx && visited[dep_idx] == 0 {
                        dfs(dep_idx, spec, resources, tbl_names, visited, order);
                    }
                }
            }
        }
        visited[idx] = 2;
        order.push(resources[idx]);
    }

    for i in 0..n {
        if visited[i] == 0 {
            dfs(i, spec, resources, &tbl_names, &mut visited, &mut order);
        }
    }
    order
}

fn effective_initial_state(r: &ResourceDecl) -> Option<&str> {
    r.initial_state.as_deref().or_else(|| r.states.first().map(|s| s.as_str()))
}

/// Walks `or.state_parent_map` transitively to find the nearest ancestor state still present in `nr`.
fn mapped_target_state<'a>(
    or: &'a ResourceDecl,
    nr: &'a ResourceDecl,
    removed_state: &str,
    fallback: &'a str,
) -> &'a str {
    let Some(mut cur_idx) = or.states.iter().position(|s| s == removed_state) else {
        return fallback;
    };
    for _ in 0..or.states.len() {
        let Some(parent_idx) = or.state_parent_map.get(cur_idx).copied().flatten() else {
            break;
        };
        if let Some(parent_name) = or.states.get(parent_idx) {
            if nr.states.contains(parent_name) {
                return parent_name.as_str();
            }
            cur_idx = parent_idx;
        } else {
            break;
        }
    }
    fallback
}

/// Safe PostgreSQL cast expression from `old_ty` (column `col_q`) to `new_ty` that never
/// aborts on empty strings, non-numeric keys, or out-of-range 64-bit integers.
fn safe_backfill_cast_expr(col_q: &str, old_ty: &ValueType, new_ty: &ValueType) -> String {
    match (sql_col_type_only(old_ty), sql_col_type_only(new_ty)) {
        ("BIGINT", "BIGINT") | ("BOOLEAN", "BOOLEAN") | ("TEXT", "TEXT") => col_q.to_string(),
        ("TEXT", "BIGINT") => format!(
            "CASE WHEN BTRIM({col}) ~ '^-?[0-9]{{1,19}}$' THEN CASE WHEN BTRIM({col})::NUMERIC BETWEEN -9223372036854775808 AND 9223372036854775807 THEN BTRIM({col})::BIGINT ELSE 0 END ELSE 0 END",
            col = col_q
        ),
        ("BOOLEAN", "BIGINT") => format!("CASE WHEN {} THEN 1 ELSE 0 END", col_q),
        ("TEXT", "BOOLEAN") => format!(
            "CASE WHEN LOWER(BTRIM({})) IN ('true', 't', '1', 'yes') THEN TRUE ELSE FALSE END",
            col_q
        ),
        ("BIGINT", "BOOLEAN") => format!("({} <> 0)", col_q),
        ("BIGINT", "TEXT") | ("BOOLEAN", "TEXT") => format!("({})::TEXT", col_q),
        _ => format!("CAST({} AS {})", col_q, sql_col_type_only(new_ty)),
    }
}

fn choose_shadow_col_raw(
    col_raw: &str,
    old_fields: &[ResolvedField<'_>],
    new_fields: &[ResolvedField<'_>],
) -> String {
    let mut existing: HashSet<String> = HashSet::from([
        "id".to_string(),
        "state".to_string(),
        "version".to_string(),
    ]);
    for rf in old_fields.iter().chain(new_fields) {
        existing.insert(rf.sql_col.clone());
    }
    let mut suffix = 2usize;
    loop {
        let candidate = cap_pg_ident(&format!("{}_v{}", col_raw, suffix));
        if !existing.contains(&candidate) {
            return candidate;
        }
        suffix += 1;
    }
}

/// Generates a 3-stage zero-downtime Expand -> Backfill -> Contract PostgreSQL migration plan.
/// - Stage 1 (`01_expand.sql`):   Backwards-compatible additions (new tables/columns, widened state checks,
///                                 shadow columns for type changes, concurrent new indexes). Deploy BEFORE new code.
/// - Stage 2 (`02_backfill.sql`): Data migration (remap removed states via `map` parent/initial, backfill shadow
///                                 columns). Run while rolling out new code.
/// - Stage 3 (`03_contract.sql`): Safe cleanup (tighten state checks with NOT VALID + VALIDATE, swap shadow
///                                 columns, recreate affected indexes, drop old columns/indexes/tables).
///                                 Deploy AFTER old code is drained.
pub fn generate_migration_sql(old: &Spec, new: &Spec) -> MigrationPlan {
    let mut expand = String::from(
        "-- transactional: false\n\
         -- (CREATE INDEX CONCURRENTLY cannot run inside a transaction block)\n\
         -- =====================================================================\n\
         -- STAGE 1: EXPAND (safe to run BEFORE deploying new application code)\n\
         -- 100% backwards-compatible with both old and new application versions.\n\
         -- =====================================================================\n\n",
    );
    let mut backfill = String::from(
        "-- =====================================================================\n\
         -- STAGE 2: BACKFILL / MIGRATE DATA (run during rollout / dual-write)\n\
         -- Migrates existing rows so Stage 3 contraction can succeed safely.\n\
         -- =====================================================================\n\n",
    );
    let mut contract = String::from(
        "-- transactional: false\n\
         -- (DROP/CREATE INDEX CONCURRENTLY cannot run inside a transaction block)\n\
         -- =====================================================================\n\
         -- STAGE 3: CONTRACT (run AFTER all old application instances are drained)\n\
         -- Tightens constraints and removes obsolete columns, indexes & tables.\n\
         -- =====================================================================\n\n",
    );

    let mut expand_ops = 0usize;
    let mut backfill_ops = 0usize;
    let mut contract_ops = 0usize;

    // 1a. Brand-new Resources in topological reference order -> Stage 1 (Expand)
    let added_resources: Vec<&ResourceDecl> = new
        .resources
        .iter()
        .filter(|nr| {
            let nr_tbl = res_sql_table(new, &nr.name);
            !old.resources.iter().any(|or| res_sql_table(old, &or.name) == nr_tbl)
        })
        .collect();
    for nr in topo_sort_resources(new, &added_resources) {
        let tbl_raw = res_sql_table(new, &nr.name);
        let tbl_q = pg_quote_ident(&tbl_raw);
        let has_states = !nr.states.is_empty();
        expand_ops += 1;

        let mut col_defs: Vec<(String, &'static str)> = vec![("\"id\" TEXT PRIMARY KEY".to_string(), "")];
        if has_states {
            let quoted: Vec<String> = nr.states.iter().map(|s| pg_quote_literal(s)).collect();
            let def = nr.initial_state.as_deref().unwrap_or(nr.states[0].as_str());
            let chk_q = pg_quote_ident(&state_check_sql_name(&tbl_raw));
            col_defs.push((
                format!(
                    "\"state\" TEXT NOT NULL DEFAULT {} CONSTRAINT {} CHECK (\"state\" IN ({}))",
                    pg_quote_literal(def),
                    chk_q,
                    quoted.join(", ")
                ),
                "",
            ));
        }

        for rf in resolve_resource_fields(nr) {
            let col_q = rf.sql_ddl_quote();
            let pii = if rf.decl.is_pii { " -- PII" } else { "" };
            let col_def = sql_col_def(&rf.decl.ty);
            col_defs.push((format!("{} {}", col_q, col_def), pii));
        }
        col_defs.push(("\"version\" BIGINT NOT NULL DEFAULT 1".to_string(), ""));

        expand.push_str(&format!("CREATE TABLE IF NOT EXISTS {} (\n", tbl_q));
        for (idx, (def_sql, trailing_comment)) in col_defs.iter().enumerate() {
            let comma = if idx + 1 < col_defs.len() { "," } else { "" };
            expand.push_str(&format!("    {}{}{}\n", def_sql, comma, trailing_comment));
        }
        expand.push_str(");\n");

        for ix in &nr.indexes {
            let raw_cols: Vec<String> = ix.columns.iter().map(|c| res_col_sql_raw(nr, c)).collect();
            let cols: Vec<String> = raw_cols.iter().map(|c| pg_quote_ident(c)).collect();
            let uniq = if ix.is_unique { "UNIQUE " } else { "" };
            let iname_q = pg_quote_ident(&idx_sql_name(&tbl_raw, &raw_cols, ix.is_unique));
            expand.push_str(&format!(
                "CREATE {}INDEX IF NOT EXISTS {} ON {} ({});\n",
                uniq,
                iname_q,
                tbl_q,
                cols.join(", ")
            ));
        }
        expand.push('\n');
    }

    // 1b. Modified Resources (matched by canonical SQL table name `res_sql_table`)
    for nr in &new.resources {
        let tbl_raw = res_sql_table(new, &nr.name);
        let Some(or) = old.resources.iter().find(|r| res_sql_table(old, &r.name) == tbl_raw) else {
            continue;
        };
        let tbl_q = pg_quote_ident(&tbl_raw);
        let chk_q = pg_quote_ident(&state_check_sql_name(&tbl_raw));
        let new_has_states = !nr.states.is_empty();
        let old_has_states = !or.states.is_empty();

        // State machine transitions:
        // - Stateless -> Stateful: add `"state"` column + CHECK constraint in Stage 1
        // - Stateful -> Stateless: drop CHECK constraint + `"state"` column in Stage 3
        // - Stateful -> Stateful: widen in Stage 1, remap removed states in Stage 2, tighten in Stage 3
        match (old_has_states, new_has_states) {
            (false, true) => {
                expand_ops += 1;
                let quoted: Vec<String> = nr.states.iter().map(|s| pg_quote_literal(s)).collect();
                let def = nr.initial_state.as_deref().unwrap_or(nr.states[0].as_str());
                expand.push_str(&format!(
                    "-- Transition {} from stateless to stateful\n\
                     ALTER TABLE {} ADD COLUMN IF NOT EXISTS \"state\" TEXT NOT NULL DEFAULT {};\n\
                     ALTER TABLE {} DROP CONSTRAINT IF EXISTS {};\n\
                     ALTER TABLE {} ADD CONSTRAINT {} CHECK (\"state\" IN ({})) NOT VALID;\n\
                     ALTER TABLE {} VALIDATE CONSTRAINT {};\n\n",
                    tbl_q,
                    tbl_q,
                    pg_quote_literal(def),
                    tbl_q,
                    chk_q,
                    tbl_q,
                    chk_q,
                    quoted.join(", "),
                    tbl_q,
                    chk_q
                ));
            }
            (true, false) => {
                contract_ops += 1;
                contract.push_str(&format!(
                    "-- Transition {} from stateful to stateless\n\
                     ALTER TABLE {} DROP CONSTRAINT IF EXISTS {};\n\
                     ALTER TABLE {} DROP COLUMN IF EXISTS \"state\";\n\n",
                    tbl_q, tbl_q, chk_q, tbl_q
                ));
            }
            (true, true) => {
                let added: Vec<&String> = nr.states.iter().filter(|s| !or.states.contains(s)).collect();
                let removed: Vec<&String> = or.states.iter().filter(|s| !nr.states.contains(s)).collect();
                let old_def = effective_initial_state(or);
                let new_def = effective_initial_state(nr);

                if !added.is_empty() {
                    expand_ops += 1;
                    let mut union_states = or.states.clone();
                    for s in &added {
                        union_states.push((*s).clone());
                    }
                    let uq: Vec<String> = union_states.iter().map(|s| pg_quote_literal(s)).collect();
                    expand.push_str(&format!(
                        "-- Widen {}.\"state\" to accept both old and new states\n\
                         ALTER TABLE {} DROP CONSTRAINT IF EXISTS {};\n\
                         ALTER TABLE {} ADD CONSTRAINT {} CHECK (\"state\" IN ({})) NOT VALID;\n\
                         ALTER TABLE {} VALIDATE CONSTRAINT {};\n\n",
                        tbl_q,
                        tbl_q,
                        chk_q,
                        tbl_q,
                        chk_q,
                        uq.join(", "),
                        tbl_q,
                        chk_q
                    ));
                }

                if !removed.is_empty() {
                    let fallback = new_def.unwrap_or(nr.states[0].as_str());
                    for rem in &removed {
                        backfill_ops += 1;
                        let target = mapped_target_state(or, nr, rem, fallback);
                        backfill.push_str(&format!(
                            "-- Remap removed state '{}.{}' -> '{}'\n\
                             UPDATE {} SET \"state\" = {} WHERE \"state\" = {};\n\n",
                            nr.name,
                            rem,
                            target,
                            tbl_q,
                            pg_quote_literal(target),
                            pg_quote_literal(rem)
                        ));
                    }

                    contract_ops += 1;
                    let nq: Vec<String> = nr.states.iter().map(|s| pg_quote_literal(s)).collect();
                    contract.push_str(&format!(
                        "-- Tighten {}.\"state\" to new state set (re-remap any rolling-deploy writes first)\n",
                        tbl_q
                    ));
                    for rem in &removed {
                        let target = mapped_target_state(or, nr, rem, fallback);
                        contract.push_str(&format!(
                            "UPDATE {} SET \"state\" = {} WHERE \"state\" = {};\n",
                            tbl_q,
                            pg_quote_literal(target),
                            pg_quote_literal(rem)
                        ));
                    }
                    contract.push_str(&format!(
                        "ALTER TABLE {} DROP CONSTRAINT IF EXISTS {};\n\
                         ALTER TABLE {} ADD CONSTRAINT {} CHECK (\"state\" IN ({})) NOT VALID;\n\
                         ALTER TABLE {} VALIDATE CONSTRAINT {};\n\n",
                        tbl_q,
                        chk_q,
                        tbl_q,
                        chk_q,
                        nq.join(", "),
                        tbl_q,
                        chk_q
                    ));
                }

                if let Some(nd) = new_def {
                    if old_def != Some(nd) {
                        contract_ops += 1;
                        contract.push_str(&format!(
                            "ALTER TABLE {} ALTER COLUMN \"state\" SET DEFAULT {};\n\n",
                            tbl_q,
                            pg_quote_literal(nd)
                        ));
                    }
                }
            }
            (false, false) => {}
        }

        // Track SQL column names whose column undergoes a 3-stage shadow swap so their indexes are
        // recreated in Stage 3 after the swap rather than created on the doomed column in Stage 1.
        let mut type_changed_cols: HashSet<String> = HashSet::new();
        let old_fields = resolve_resource_fields(or);
        let new_fields = resolve_resource_fields(nr);

        // Columns: matched by resolved SQL column name (`resolve_resource_fields`) so `user_id` -> `userId`
        // never drops `"user_id"`, `id`/`version` map to `"f_id"`/`"f_version"`, and `fooBar`/`foo_bar`
        // deduplicate identically to `codegen_zig`.
        for nf in &new_fields {
            let col_raw = &nf.sql_col;
            let col_q = nf.sql_ddl_quote();
            let old_match = old_fields.iter().find(|of| of.sql_col == *col_raw);
            match old_match {
                None => {
                    expand_ops += 1;
                    let pii = if nf.decl.is_pii { " -- PII" } else { "" };
                    expand.push_str(&format!(
                        "ALTER TABLE {} ADD COLUMN IF NOT EXISTS {} {};{}\n",
                        tbl_q,
                        col_q,
                        sql_col_def(&nf.decl.ty),
                        pii
                    ));
                }
                Some(of) if sql_col_type_only(&of.decl.ty) != sql_col_type_only(&nf.decl.ty) => {
                    type_changed_cols.insert(col_raw.clone());
                    let new_ty = sql_col_type_only(&nf.decl.ty);
                    let def_lit = sql_default_literal(&nf.decl.ty);
                    let shadow_raw = choose_shadow_col_raw(col_raw, &old_fields, &new_fields);
                    let shadow_q = pg_quote_ident(&shadow_raw);

                    expand_ops += 1;
                    expand.push_str(&format!(
                        "-- Type change on {}.{}: add shadow column {} (avoid table rewrite lock)\n\
                         ALTER TABLE {} ADD COLUMN IF NOT EXISTS {} {};\n\n",
                        tbl_q, col_q, shadow_q, tbl_q, shadow_q, new_ty
                    ));

                    backfill_ops += 1;
                    let cast_expr = safe_backfill_cast_expr(&col_q, &of.decl.ty, &nf.decl.ty);
                    backfill.push_str(&format!(
                        "-- Backfill shadow column {}.{} from {}\n\
                         UPDATE {} SET {} = {} WHERE {} IS NULL;\n\n",
                        tbl_q, shadow_q, col_q, tbl_q, shadow_q, cast_expr, shadow_q
                    ));

                    // Stage 3: backfill any rows written to `old_col` during the rolling deploy
                    // BEFORE dropping `old_col` so zero rolling-deploy writes are lost!
                    contract_ops += 1;
                    contract.push_str(&format!(
                        "-- Swap shadow column {}.{} into {} and restore NOT NULL / DEFAULT\n\
                         UPDATE {} SET {} = {} WHERE {} IS NULL;\n\
                         UPDATE {} SET {} = {} WHERE {} IS NULL;\n\
                         ALTER TABLE {} DROP COLUMN IF EXISTS {};\n\
                         ALTER TABLE {} RENAME COLUMN {} TO {};\n\
                         ALTER TABLE {} ALTER COLUMN {} SET NOT NULL;\n\
                         ALTER TABLE {} ALTER COLUMN {} SET DEFAULT {};\n\n",
                        tbl_q,
                        shadow_q,
                        col_q,
                        tbl_q,
                        shadow_q,
                        cast_expr,
                        shadow_q,
                        tbl_q,
                        shadow_q,
                        def_lit,
                        shadow_q,
                        tbl_q,
                        col_q,
                        tbl_q,
                        shadow_q,
                        col_q,
                        tbl_q,
                        col_q,
                        tbl_q,
                        col_q,
                        def_lit
                    ));
                }
                _ => {}
            }
        }

        // Removed columns -> Stage 3 (Contract)
        for of in &old_fields {
            if !new_fields.iter().any(|nf| nf.sql_col == of.sql_col) {
                contract_ops += 1;
                contract.push_str(&format!(
                    "ALTER TABLE {} DROP COLUMN IF EXISTS {};\n",
                    tbl_q,
                    of.sql_ddl_quote()
                ));
            }
        }

        let old_sql_cols = |cols: &[String]| -> Vec<String> {
            cols.iter().map(|c| res_col_sql_raw(or, c)).collect()
        };
        let new_sql_cols = |cols: &[String]| -> Vec<String> {
            cols.iter().map(|c| res_col_sql_raw(nr, c)).collect()
        };

        // Added indexes -> Stage 1 (Expand, CONCURRENTLY), unless touching a type-changed column
        // (those are (re)created in Stage 3 after the shadow column swap).
        for nix in &nr.indexes {
            let nix_sql_cols = new_sql_cols(&nix.columns);
            if nix_sql_cols.iter().any(|c| type_changed_cols.contains(c)) {
                continue;
            }
            let existed = or
                .indexes
                .iter()
                .any(|oix| oix.is_unique == nix.is_unique && old_sql_cols(&oix.columns) == nix_sql_cols);
            if !existed {
                expand_ops += 1;
                let cols: Vec<String> = nix_sql_cols.iter().map(|c| pg_quote_ident(c)).collect();
                let uniq = if nix.is_unique { "UNIQUE " } else { "" };
                let iname_q = pg_quote_ident(&idx_sql_name(&tbl_raw, &nix_sql_cols, nix.is_unique));
                expand.push_str(&format!(
                    "CREATE {}INDEX CONCURRENTLY IF NOT EXISTS {} ON {} ({});\n",
                    uniq,
                    iname_q,
                    tbl_q,
                    cols.join(", ")
                ));
            }
        }

        // Dropped indexes -> Stage 3 (Contract, CONCURRENTLY).
        // `uidx_...` vs `idx_...` distinguishes unique from non-unique indexes, so upgrading
        // `index (col)` -> `unique index (col)` creates `uidx_...` in Stage 1 and drops `idx_...` here!
        for oix in &or.indexes {
            let oix_sql_cols = old_sql_cols(&oix.columns);
            if oix_sql_cols.iter().any(|c| type_changed_cols.contains(c)) {
                continue;
            }
            let kept = nr
                .indexes
                .iter()
                .any(|nix| nix.is_unique == oix.is_unique && new_sql_cols(&nix.columns) == oix_sql_cols);
            if !kept {
                contract_ops += 1;
                let iname_q = pg_quote_ident(&idx_sql_name(&tbl_raw, &oix_sql_cols, oix.is_unique));
                contract.push_str(&format!(
                    "DROP INDEX CONCURRENTLY IF EXISTS {};\n",
                    iname_q
                ));
            }
        }

        // Recreate indexes touching type-changed columns in Stage 3 after shadow swap.
        for nix in &nr.indexes {
            let nix_sql_cols = new_sql_cols(&nix.columns);
            if nix_sql_cols.iter().any(|c| type_changed_cols.contains(c)) {
                contract_ops += 1;
                let cols: Vec<String> = nix_sql_cols.iter().map(|c| pg_quote_ident(c)).collect();
                let uniq = if nix.is_unique { "UNIQUE " } else { "" };
                let iname_q = pg_quote_ident(&idx_sql_name(&tbl_raw, &nix_sql_cols, nix.is_unique));
                contract.push_str(&format!(
                    "CREATE {}INDEX CONCURRENTLY IF NOT EXISTS {} ON {} ({});\n",
                    uniq,
                    iname_q,
                    tbl_q,
                    cols.join(", ")
                ));
            }
        }
    }

    // 2. Removed Resources in reverse topological reference order -> Stage 3
    let removed_resources: Vec<&ResourceDecl> = old
        .resources
        .iter()
        .filter(|or| {
            let or_tbl = res_sql_table(old, &or.name);
            !new.resources.iter().any(|nr| res_sql_table(new, &nr.name) == or_tbl)
        })
        .collect();
    if !removed_resources.is_empty() {
        let mut drop_order = topo_sort_resources(old, &removed_resources);
        drop_order.reverse();
        for or in drop_order {
            let tbl_q = pg_quote_ident(&res_sql_table(old, &or.name));
            contract_ops += 1;
            contract.push_str(&format!("DROP TABLE IF EXISTS {};\n", tbl_q));
        }
    }

    // 3. Relations (`rel_<slug>`) added in Stage 1 / removed in Stage 3
    for nr in &new.relations {
        let nr_tbl = rel_sql_table(new, &nr.name);
        if !old.relations.iter().any(|or| rel_sql_table(old, &or.name) == nr_tbl) {
            let rel_q = pg_quote_ident(&nr_tbl);
            expand_ops += 1;
            expand.push_str(&format!(
                "\nCREATE TABLE IF NOT EXISTS {} (\n\
                 \x20   \"left_id\"  TEXT NOT NULL,\n\
                 \x20   \"right_id\" TEXT NOT NULL,\n\
                 \x20   PRIMARY KEY (\"left_id\", \"right_id\")\n\
                 );\n",
                rel_q
            ));
        }
    }
    for or in &old.relations {
        let or_tbl = rel_sql_table(old, &or.name);
        if !new.relations.iter().any(|nr| rel_sql_table(new, &nr.name) == or_tbl) {
            let rel_q = pg_quote_ident(&or_tbl);
            contract_ops += 1;
            contract.push_str(&format!("DROP TABLE IF EXISTS {};\n", rel_q));
        }
    }

    // 4. Infrastructure tables (`idempotency_keys` & `outbox_events`) -> Stage 1 (Expand)
    let old_idem = old.actions.iter().any(|a| a.idempotent)
        || old.events.iter().any(|e| e.idempotent);
    let new_idem = new.actions.iter().any(|a| a.idempotent)
        || new.events.iter().any(|e| e.idempotent);
    if !old_idem && new_idem {
        expand_ops += 1;
        expand.push_str(
            "\nCREATE TABLE IF NOT EXISTS \"idempotency_keys\" (\n\
             \x20   \"scope_name\" TEXT NOT NULL,\n\
             \x20   \"idem_key\"   TEXT NOT NULL,\n\
             \x20   \"status\"     TEXT NOT NULL DEFAULT 'inflight',\n\
             \x20   \"outcome\"    TEXT NOT NULL DEFAULT '',\n\
             \x20   \"value_json\" TEXT,\n\
             \x20   \"created_at\" TIMESTAMPTZ NOT NULL DEFAULT NOW(),\n\
             \x20   PRIMARY KEY (\"scope_name\", \"idem_key\")\n\
             );\n",
        );
    }

    if old.events.is_empty() && !new.events.is_empty() {
        expand_ops += 1;
        expand.push_str(
            "\nCREATE TABLE IF NOT EXISTS \"outbox_events\" (\n\
             \x20   \"id\"           BIGSERIAL PRIMARY KEY,\n\
             \x20   \"event_name\"   TEXT NOT NULL,\n\
             \x20   \"payload_json\" JSONB NOT NULL,\n\
             \x20   \"created_at\"   TIMESTAMPTZ NOT NULL DEFAULT NOW(),\n\
             \x20   \"published_at\" TIMESTAMPTZ\n\
             );\n\
             CREATE INDEX CONCURRENTLY IF NOT EXISTS \"idx_outbox_unpublished\" ON \"outbox_events\" (\"created_at\") WHERE \"published_at\" IS NULL;\n",
        );
    }

    if expand_ops == 0 {
        expand.push_str("-- No expand operations required.\n");
    }
    if backfill_ops == 0 {
        backfill.push_str("-- No backfill operations required.\n");
    }
    if contract_ops == 0 {
        contract.push_str("-- No contract operations required.\n");
    }

    MigrationPlan {
        expand_sql: expand,
        backfill_sql: backfill,
        contract_sql: contract,
        expand_ops,
        backfill_ops,
        contract_ops,
    }
}
