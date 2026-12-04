//! 3-stage zero-downtime PostgreSQL migration generator (`Expand -> Backfill -> Contract`).

use std::collections::HashSet;

use crate::ast::*;
use super::same_type;

pub struct MigrationPlan {
    pub expand_sql: String,
    pub backfill_sql: String,
    pub contract_sql: String,
    pub expand_ops: usize,
    pub backfill_ops: usize,
    pub contract_ops: usize,
}

/// Converts a `.bspec` identifier into the exact snake_case SQL identifier used by
/// `codegen_zig.rs` (`FXOrder` -> `fx_order`, `ID` -> `id`, `userId` -> `user_id`).
pub(crate) fn to_sql_ident(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    for (i, &ch) in chars.iter().enumerate() {
        if ch == '.' || ch == '-' || ch == ' ' {
            if !out.ends_with('_') {
                out.push('_');
            }
        } else if ch.is_ascii_uppercase() {
            let prev_lower = i > 0 && chars[i - 1].is_ascii_lowercase();
            let next_lower = i + 1 < chars.len() && chars[i + 1].is_ascii_lowercase();
            if i > 0 && !out.ends_with('_') && (prev_lower || next_lower) {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    out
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

fn sql_non_ref_col_def(ty: &ValueType) -> String {
    format!("{} NOT NULL DEFAULT {}", sql_col_type_only(ty), sql_default_literal(ty))
}

fn idx_name_raw(tbl_raw: &str, cols: &[String], is_unique: bool) -> String {
    let prefix = if is_unique { "uidx" } else { "idx" };
    let joined: Vec<String> = cols.iter().map(|c| to_sql_ident(c)).collect();
    format!("{}_{}_{}", prefix, tbl_raw, joined.join("_"))
}

fn fk_constraint_raw(tbl_raw: &str, col_raw: &str) -> String {
    format!("fk_{}_{}", tbl_raw, col_raw)
}

fn state_check_raw(tbl_raw: &str) -> String {
    format!("{}_state_check", tbl_raw)
}

fn is_reserved_system_col(col_raw: &str, has_states: bool) -> bool {
    col_raw == "id" || col_raw == "version" || (has_states && col_raw == "state")
}

/// Orders `resources` so referenced targets come before referencing resources (`Customer`
/// before `Order` when `Order` has `ref Customer`). Preserves declaration order when
/// unconstrained; any cycle is broken deterministically and handled via deferred `ALTER TABLE`.
fn topo_sort_resources<'a>(resources: &'a [&'a ResourceDecl]) -> Vec<&'a ResourceDecl> {
    let n = resources.len();
    let mut visited = vec![0u8; n]; // 0 = unvisited, 1 = visiting, 2 = done
    let mut order = Vec::with_capacity(n);

    fn dfs<'a>(
        idx: usize,
        resources: &'a [&'a ResourceDecl],
        visited: &mut [u8],
        order: &mut Vec<&'a ResourceDecl>,
    ) {
        visited[idx] = 1;
        for f in &resources[idx].fields {
            if let ValueType::Resource { name: target_name, .. } = &f.ty {
                if let Some(dep_idx) = resources.iter().position(|r| &r.name == target_name) {
                    if dep_idx != idx && visited[dep_idx] == 0 {
                        dfs(dep_idx, resources, visited, order);
                    }
                }
            }
        }
        visited[idx] = 2;
        order.push(resources[idx]);
    }

    for i in 0..n {
        if visited[i] == 0 {
            dfs(i, resources, &mut visited, &mut order);
        }
    }
    order
}

fn effective_initial_state(r: &ResourceDecl) -> Option<&str> {
    r.initial_state.as_deref().or_else(|| r.states.first().map(|s| s.as_str()))
}

/// Walks `or.state_parent_map` transitively to find the nearest ancestor state still present in `nr`.
fn mapped_target_state<'a>(or: &'a ResourceDecl, nr: &'a ResourceDecl, removed_state: &str, fallback: &'a str) -> &'a str {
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
/// aborts on empty strings or non-numeric keys.
fn safe_backfill_cast_expr(col_q: &str, old_ty: &ValueType, new_ty: &ValueType) -> String {
    match (sql_col_type_only(old_ty), sql_col_type_only(new_ty)) {
        ("BIGINT", "BIGINT") | ("BOOLEAN", "BOOLEAN") | ("TEXT", "TEXT") => col_q.to_string(),
        ("TEXT", "BIGINT") => format!(
            "CASE WHEN BTRIM({col}) ~ '^-?[0-9]+$' THEN NULLIF(BTRIM({col}), '')::BIGINT ELSE 0 END",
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

fn choose_shadow_col_raw(col_raw: &str, or: &ResourceDecl, nr: &ResourceDecl) -> String {
    let mut existing: HashSet<String> = HashSet::from([
        "id".to_string(),
        "state".to_string(),
        "version".to_string(),
    ]);
    for f in or.fields.iter().chain(&nr.fields) {
        existing.insert(to_sql_ident(&f.name));
    }
    let mut suffix = 2usize;
    loop {
        let candidate = format!("{}_v{}", col_raw, suffix);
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
///                                 and reference columns). Run while rolling out new code.
/// - Stage 3 (`03_contract.sql`): Safe cleanup (tighten state/FK checks with NOT VALID + VALIDATE, swap shadow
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

    // Track tables already present in the database so inline REFERENCES only point at existing tables.
    let mut available_tables: HashSet<String> = old.resources.iter().map(|r| r.name.clone()).collect();
    let mut deferred_new_table_fks: Vec<(String, String, String, String)> = Vec::new(); // (tbl_raw, col_raw, target_raw, fk_raw)

    // 1a. Brand-new Resources in topological FK order -> Stage 1 (Expand)
    let added_resources: Vec<&ResourceDecl> = new
        .resources
        .iter()
        .filter(|nr| !old.resources.iter().any(|or| or.name == nr.name))
        .collect();
    for nr in topo_sort_resources(&added_resources) {
        let tbl_raw = to_sql_ident(&nr.name);
        let tbl_q = pg_quote_ident(&tbl_raw);
        let has_states = !nr.states.is_empty();
        expand_ops += 1;

        let mut col_defs: Vec<(String, &'static str)> = vec![("\"id\" TEXT PRIMARY KEY".to_string(), "")];
        if has_states {
            let quoted: Vec<String> = nr.states.iter().map(|s| pg_quote_literal(s)).collect();
            let def = nr.initial_state.as_deref().unwrap_or(nr.states[0].as_str());
            let chk_q = pg_quote_ident(&state_check_raw(&tbl_raw));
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

        let mut emitted_cols: HashSet<String> = HashSet::new();
        for f in &nr.fields {
            let col_raw = to_sql_ident(&f.name);
            if is_reserved_system_col(&col_raw, has_states) || !emitted_cols.insert(col_raw.clone()) {
                expand.push_str(&format!(
                    "-- Skipped field '{}.{}' (collides with column '{}')\n",
                    nr.name, f.name, col_raw
                ));
                continue;
            }
            let col_q = pg_quote_ident(&col_raw);
            let pii = if f.is_pii { " -- PII / SENSITIVE" } else { "" };
            let col_def = match &f.ty {
                ValueType::Resource { name: target_res, .. } => {
                    let target_raw = to_sql_ident(target_res);
                    let fk_raw = fk_constraint_raw(&tbl_raw, &col_raw);
                    if target_res == &nr.name || available_tables.contains(target_res) {
                        format!(
                            "TEXT NOT NULL CONSTRAINT {} REFERENCES {}(\"id\")",
                            pg_quote_ident(&fk_raw),
                            pg_quote_ident(&target_raw)
                        )
                    } else {
                        deferred_new_table_fks.push((tbl_raw.clone(), col_raw, target_raw, fk_raw));
                        "TEXT NOT NULL DEFAULT ''".to_string()
                    }
                }
                other => sql_non_ref_col_def(other),
            };
            col_defs.push((format!("{} {}", col_q, col_def), pii));
        }
        col_defs.push(("\"version\" BIGINT NOT NULL DEFAULT 1".to_string(), ""));

        expand.push_str(&format!("CREATE TABLE IF NOT EXISTS {} (\n", tbl_q));
        for (idx, (def_sql, trailing_comment)) in col_defs.iter().enumerate() {
            let comma = if idx + 1 < col_defs.len() { "," } else { "" };
            expand.push_str(&format!("    {}{}{}\n", def_sql, comma, trailing_comment));
        }
        expand.push_str(");\n");
        available_tables.insert(nr.name.clone());

        for ix in &nr.indexes {
            let cols: Vec<String> = ix.columns.iter().map(|c| pg_quote_ident(&to_sql_ident(c))).collect();
            let uniq = if ix.is_unique { "UNIQUE " } else { "" };
            let iname_q = pg_quote_ident(&idx_name_raw(&tbl_raw, &ix.columns, ix.is_unique));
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

    for (tbl_raw, col_raw, target_raw, fk_raw) in deferred_new_table_fks {
        expand.push_str(&format!(
            "ALTER TABLE {} ALTER COLUMN {} DROP DEFAULT;\n\
             ALTER TABLE {} ADD CONSTRAINT {} FOREIGN KEY ({}) REFERENCES {}(\"id\");\n\n",
            pg_quote_ident(&tbl_raw),
            pg_quote_ident(&col_raw),
            pg_quote_ident(&tbl_raw),
            pg_quote_ident(&fk_raw),
            pg_quote_ident(&col_raw),
            pg_quote_ident(&target_raw)
        ));
    }

    // 1b. Modified Resources
    for nr in &new.resources {
        let Some(or) = old.resources.iter().find(|r| r.name == nr.name) else {
            continue;
        };
        let tbl_raw = to_sql_ident(&nr.name);
        let tbl_q = pg_quote_ident(&tbl_raw);
        let chk_q = pg_quote_ident(&state_check_raw(&tbl_raw));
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
                        "-- Tighten {}.\"state\" to new state set (zero-downtime NOT VALID + VALIDATE)\n\
                         ALTER TABLE {} DROP CONSTRAINT IF EXISTS {};\n\
                         ALTER TABLE {} ADD CONSTRAINT {} CHECK (\"state\" IN ({})) NOT VALID;\n\
                         ALTER TABLE {} VALIDATE CONSTRAINT {};\n\n",
                        tbl_q,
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

        // Track fields whose column undergoes a 3-stage shadow swap so their indexes are
        // recreated in Stage 3 after the swap rather than created on the doomed column in Stage 1.
        let mut type_changed_fields: HashSet<String> = HashSet::new();

        // Columns: added (Expand; 3-stage FK for `ref`) / type-changed (3-stage shadow column)
        for nf in &nr.fields {
            let col_raw = to_sql_ident(&nf.name);
            if is_reserved_system_col(&col_raw, new_has_states) {
                continue;
            }
            let col_q = pg_quote_ident(&col_raw);
            match or.fields.iter().find(|f| f.name == nf.name) {
                None => {
                    expand_ops += 1;
                    let pii = if nf.is_pii { " -- PII / SENSITIVE" } else { "" };
                    match &nf.ty {
                        ValueType::Resource { name: target_res, .. } => {
                            let target_raw = to_sql_ident(target_res);
                            let target_q = pg_quote_ident(&target_raw);
                            let fk_q = pg_quote_ident(&fk_constraint_raw(&tbl_raw, &col_raw));
                            // Stage 1: add nullable-safe `TEXT NOT NULL DEFAULT ''` without FK so
                            // non-empty tables and old application writers do not fail immediately.
                            expand.push_str(&format!(
                                "ALTER TABLE {} ADD COLUMN IF NOT EXISTS {} TEXT NOT NULL DEFAULT '';{}\n",
                                tbl_q, col_q, pii
                            ));
                            // Stage 2: backfill pre-existing rows before FK validation.
                            backfill_ops += 1;
                            backfill.push_str(&format!(
                                "-- Backfill new reference column {}.{} -> {}(\"id\")\n\
                                 UPDATE {} SET {} = (SELECT \"id\" FROM {} ORDER BY \"id\" LIMIT 1) WHERE {} = '' AND EXISTS (SELECT 1 FROM {});\n\n",
                                tbl_q, col_q, target_q, tbl_q, col_q, target_q, col_q, target_q
                            ));
                            // Stage 3: attach and validate FK constraint without holding ACCESS EXCLUSIVE during scan.
                            contract_ops += 1;
                            contract.push_str(&format!(
                                "-- Enforce foreign key on {}.{}\n\
                                 ALTER TABLE {} ALTER COLUMN {} DROP DEFAULT;\n\
                                 ALTER TABLE {} DROP CONSTRAINT IF EXISTS {};\n\
                                 ALTER TABLE {} ADD CONSTRAINT {} FOREIGN KEY ({}) REFERENCES {}(\"id\") NOT VALID;\n\
                                 ALTER TABLE {} VALIDATE CONSTRAINT {};\n\n",
                                tbl_q, col_q, tbl_q, col_q, tbl_q, fk_q, tbl_q, fk_q, col_q, target_q, tbl_q, fk_q
                            ));
                        }
                        other => {
                            expand.push_str(&format!(
                                "ALTER TABLE {} ADD COLUMN IF NOT EXISTS {} {};{}\n",
                                tbl_q,
                                col_q,
                                sql_non_ref_col_def(other),
                                pii
                            ));
                        }
                    }
                }
                Some(of) if !same_type(&of.ty, &nf.ty) => {
                    type_changed_fields.insert(nf.name.clone());
                    let new_ty = sql_col_type_only(&nf.ty);
                    let def_lit = sql_default_literal(&nf.ty);
                    let shadow_raw = choose_shadow_col_raw(&col_raw, or, nr);
                    let shadow_q = pg_quote_ident(&shadow_raw);

                    expand_ops += 1;
                    expand.push_str(&format!(
                        "-- Type change on {}.{}: add shadow column {} (avoid table rewrite lock)\n\
                         ALTER TABLE {} ADD COLUMN IF NOT EXISTS {} {};\n\n",
                        tbl_q, col_q, shadow_q, tbl_q, shadow_q, new_ty
                    ));

                    backfill_ops += 1;
                    let cast_expr = safe_backfill_cast_expr(&col_q, &of.ty, &nf.ty);
                    backfill.push_str(&format!(
                        "-- Backfill shadow column {}.{} from {}\n\
                         UPDATE {} SET {} = {} WHERE {} IS NULL;\n\n",
                        tbl_q, shadow_q, col_q, tbl_q, shadow_q, cast_expr, shadow_q
                    ));
                    if let ValueType::Resource { name: target_res, .. } = &nf.ty {
                        let target_q = pg_quote_ident(&to_sql_ident(target_res));
                        backfill.push_str(&format!(
                            "UPDATE {} SET {} = (SELECT \"id\" FROM {} ORDER BY \"id\" LIMIT 1) WHERE ({} = '' OR NOT EXISTS (SELECT 1 FROM {} WHERE \"id\" = {}.{})) AND EXISTS (SELECT 1 FROM {});\n\n",
                            tbl_q, shadow_q, target_q, shadow_q, target_q, tbl_q, shadow_q, target_q
                        ));
                    }

                    contract_ops += 1;
                    contract.push_str(&format!(
                        "-- Swap shadow column {}.{} into {} and restore NOT NULL / DEFAULT\n\
                         ALTER TABLE {} DROP COLUMN IF EXISTS {};\n\
                         ALTER TABLE {} RENAME COLUMN {} TO {};\n\
                         UPDATE {} SET {} = {} WHERE {} IS NULL;\n\
                         ALTER TABLE {} ALTER COLUMN {} SET NOT NULL;\n",
                        tbl_q,
                        shadow_q,
                        col_q,
                        tbl_q,
                        col_q,
                        tbl_q,
                        shadow_q,
                        col_q,
                        tbl_q,
                        col_q,
                        def_lit,
                        col_q,
                        tbl_q,
                        col_q
                    ));
                    if let ValueType::Resource { name: target_res, .. } = &nf.ty {
                        let target_q = pg_quote_ident(&to_sql_ident(target_res));
                        let fk_q = pg_quote_ident(&fk_constraint_raw(&tbl_raw, &col_raw));
                        contract.push_str(&format!(
                            "ALTER TABLE {} ADD CONSTRAINT {} FOREIGN KEY ({}) REFERENCES {}(\"id\") NOT VALID;\n\
                             ALTER TABLE {} VALIDATE CONSTRAINT {};\n\n",
                            tbl_q, fk_q, col_q, target_q, tbl_q, fk_q
                        ));
                    } else {
                        contract.push_str(&format!(
                            "ALTER TABLE {} ALTER COLUMN {} SET DEFAULT {};\n\n",
                            tbl_q, col_q, def_lit
                        ));
                    }
                }
                _ => {}
            }
        }

        // Removed columns -> Stage 3 (Contract), run BEFORE dropping removed referenced tables!
        for of in &or.fields {
            let col_raw = to_sql_ident(&of.name);
            if is_reserved_system_col(&col_raw, old_has_states) {
                continue;
            }
            if !nr.fields.iter().any(|f| f.name == of.name) {
                contract_ops += 1;
                contract.push_str(&format!(
                    "ALTER TABLE {} DROP COLUMN IF EXISTS {};\n",
                    tbl_q,
                    pg_quote_ident(&col_raw)
                ));
            }
        }

        // Added indexes -> Stage 1 (Expand, CONCURRENTLY), unless touching a type-changed column
        // (those are (re)created in Stage 3 after the shadow column swap).
        for nix in &nr.indexes {
            let touches_type_changed = nix.columns.iter().any(|c| type_changed_fields.contains(c));
            if touches_type_changed {
                continue;
            }
            let existed = or
                .indexes
                .iter()
                .any(|oix| oix.is_unique == nix.is_unique && oix.columns == nix.columns);
            if !existed {
                expand_ops += 1;
                let cols: Vec<String> = nix.columns.iter().map(|c| pg_quote_ident(&to_sql_ident(c))).collect();
                let uniq = if nix.is_unique { "UNIQUE " } else { "" };
                let iname_q = pg_quote_ident(&idx_name_raw(&tbl_raw, &nix.columns, nix.is_unique));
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
        // Note: `uidx_...` vs `idx_...` distinguishes unique from non-unique indexes, so upgrading
        // `index (col)` -> `unique index (col)` creates `uidx_...` in Stage 1 and drops `idx_...` here!
        for oix in &or.indexes {
            let dropped_by_col_swap = oix.columns.iter().any(|c| type_changed_fields.contains(c));
            if dropped_by_col_swap {
                continue;
            }
            let kept = nr
                .indexes
                .iter()
                .any(|nix| nix.is_unique == oix.is_unique && nix.columns == oix.columns);
            if !kept {
                contract_ops += 1;
                let iname_q = pg_quote_ident(&idx_name_raw(&tbl_raw, &oix.columns, oix.is_unique));
                contract.push_str(&format!(
                    "DROP INDEX CONCURRENTLY IF EXISTS {};\n",
                    iname_q
                ));
            }
        }

        // Recreate indexes touching type-changed columns in Stage 3 after shadow swap.
        for nix in &nr.indexes {
            if nix.columns.iter().any(|c| type_changed_fields.contains(c)) {
                contract_ops += 1;
                let cols: Vec<String> = nix.columns.iter().map(|c| pg_quote_ident(&to_sql_ident(c))).collect();
                let uniq = if nix.is_unique { "UNIQUE " } else { "" };
                let iname_q = pg_quote_ident(&idx_name_raw(&tbl_raw, &nix.columns, nix.is_unique));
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

    // 2. Removed Resources in reverse topological FK order (children dropped before parents) -> Stage 3
    let removed_resources: Vec<&ResourceDecl> = old
        .resources
        .iter()
        .filter(|or| !new.resources.iter().any(|nr| nr.name == or.name))
        .collect();
    if !removed_resources.is_empty() {
        let mut drop_order = topo_sort_resources(&removed_resources);
        drop_order.reverse();

        // Drop any cyclic FK constraints among removed tables before dropping the tables.
        let mut dropped_so_far: HashSet<&str> = HashSet::new();
        for &or in &drop_order {
            dropped_so_far.insert(or.name.as_str());
            for f in &or.fields {
                if let ValueType::Resource { name: target_res, .. } = &f.ty {
                    if target_res != &or.name
                        && removed_resources.iter().any(|r| &r.name == target_res)
                        && dropped_so_far.contains(target_res.as_str())
                    {
                        let tbl_raw = to_sql_ident(&or.name);
                        let col_raw = to_sql_ident(&f.name);
                        contract.push_str(&format!(
                            "ALTER TABLE IF EXISTS {} DROP CONSTRAINT IF EXISTS {};\n",
                            pg_quote_ident(&tbl_raw),
                            pg_quote_ident(&fk_constraint_raw(&tbl_raw, &col_raw))
                        ));
                    }
                }
            }
        }

        for or in drop_order {
            let tbl_q = pg_quote_ident(&to_sql_ident(&or.name));
            contract_ops += 1;
            contract.push_str(&format!("DROP TABLE IF EXISTS {};\n", tbl_q));
        }
    }

    // 3. Relations (`rel_<name>`) added in Stage 1 / removed in Stage 3
    for nr in &new.relations {
        if !old.relations.iter().any(|or| or.name == nr.name) {
            let rel_q = pg_quote_ident(&format!("rel_{}", to_sql_ident(&nr.name)));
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
        if !new.relations.iter().any(|nr| nr.name == or.name) {
            let rel_q = pg_quote_ident(&format!("rel_{}", to_sql_ident(&or.name)));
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
             \x20   \"action_name\" TEXT NOT NULL,\n\
             \x20   \"idem_key\"    TEXT NOT NULL,\n\
             \x20   \"created_at\"  TIMESTAMPTZ NOT NULL DEFAULT NOW(),\n\
             \x20   PRIMARY KEY (\"action_name\", \"idem_key\")\n\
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
