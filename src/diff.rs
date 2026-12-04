mod implication;

use crate::ast::*;
use implication::{permissions_imply, rules_imply, Implication};

#[derive(Debug, Clone, PartialEq)]
pub struct BreakingChange {
    pub kind: &'static str,
    pub subject: String,
    pub message: String,
}

/// Compares two resolved specs (`old` vs `new`) and reports breaking contract/schema changes.
/// Both specs must be resolved for the same layer.
pub fn diff_specs(old: &Spec, new: &Spec) -> Vec<BreakingChange> {
    let mut out = Vec::new();
    diff_resources(old, new, &mut out);
    diff_actions(old, new, &mut out);
    diff_events(old, new, &mut out);
    diff_access_hierarchy(old, new, &mut out);
    diff_privileged_memberships(old, new, &mut out);
    diff_named_declarations(old, new, &mut out);
    diff_liveness(old, new, &mut out);
    out
}

pub struct MigrationPlan {
    pub expand_sql: String,
    pub backfill_sql: String,
    pub contract_sql: String,
    pub expand_ops: usize,
    pub backfill_ops: usize,
    pub contract_ops: usize,
}

fn to_snake(s: &str) -> String {
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if ch == '.' || ch == '-' || ch == ' ' {
            out.push('_');
        } else if ch.is_ascii_uppercase() {
            if i > 0 && !out.ends_with('_') {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    out
}

fn sql_col_def(f: &FieldDecl) -> String {
    match &f.ty {
        ValueType::Int => "BIGINT NOT NULL DEFAULT 0".to_string(),
        ValueType::Bool => "BOOLEAN NOT NULL DEFAULT FALSE".to_string(),
        ValueType::Key | ValueType::Actor => "TEXT NOT NULL DEFAULT ''".to_string(),
        ValueType::Resource { name, .. } => {
            format!("TEXT NOT NULL REFERENCES {}(id)", to_snake(name))
        }
        _ => "TEXT NOT NULL DEFAULT ''".to_string(),
    }
}

fn sql_col_type_only(f: &FieldDecl) -> &'static str {
    match &f.ty {
        ValueType::Int => "BIGINT",
        ValueType::Bool => "BOOLEAN",
        _ => "TEXT",
    }
}

fn idx_name(tbl: &str, cols: &[String]) -> String {
    let joined: Vec<String> = cols.iter().map(|c| to_snake(c)).collect();
    format!("idx_{}_{}", tbl, joined.join("_"))
}

/// Generates a 3-stage zero-downtime Expand -> Backfill -> Contract PostgreSQL migration plan.
/// - Stage 1 (`01_expand.sql`):   Backwards-compatible additions (new tables/columns, widened state checks,
///                                 shadow columns for type changes, concurrent new indexes). Deploy BEFORE new code.
/// - Stage 2 (`02_backfill.sql`): Data migration (remap removed states via `map` parent/initial, backfill shadow
///                                 columns). Run while rolling out new code.
/// - Stage 3 (`03_contract.sql`): Safe cleanup (tighten state checks with NOT VALID + VALIDATE, swap shadow
///                                 columns, drop old columns/indexes/tables). Deploy AFTER old code is drained.
pub fn generate_migration_sql(old: &Spec, new: &Spec) -> MigrationPlan {
    let mut expand = String::from(
        "-- =====================================================================\n\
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
        "-- =====================================================================\n\
         -- STAGE 3: CONTRACT (run AFTER all old application instances are drained)\n\
         -- Tightens constraints and removes obsolete columns, indexes & tables.\n\
         -- =====================================================================\n\n",
    );

    let mut expand_ops = 0usize;
    let mut backfill_ops = 0usize;
    let mut contract_ops = 0usize;

    // 1. Added & Modified Resources
    for nr in &new.resources {
        let tbl = to_snake(&nr.name);
        let Some(or) = old.resources.iter().find(|r| r.name == nr.name) else {
            // Brand new table -> Stage 1 (Expand)
            expand_ops += 1;
            expand.push_str(&format!("CREATE TABLE IF NOT EXISTS {} (\n    id TEXT PRIMARY KEY", tbl));
            if !nr.states.is_empty() {
                let quoted: Vec<String> = nr.states.iter().map(|s| format!("'{}'", s)).collect();
                let def = nr.initial_state.as_deref().unwrap_or(nr.states[0].as_str());
                expand.push_str(&format!(
                    ",\n    state TEXT NOT NULL DEFAULT '{}' CONSTRAINT {}_state_check CHECK (state IN ({}))",
                    def,
                    tbl,
                    quoted.join(", ")
                ));
            }
            for f in &nr.fields {
                let pii = if f.is_pii { " -- PII / SENSITIVE" } else { "" };
                expand.push_str(&format!(",\n    {} {}{}", to_snake(&f.name), sql_col_def(f), pii));
            }
            expand.push_str(",\n    version BIGINT NOT NULL DEFAULT 0\n);\n");
            for ix in &nr.indexes {
                let cols: Vec<String> = ix.columns.iter().map(|c| to_snake(c)).collect();
                let uniq = if ix.is_unique { "UNIQUE " } else { "" };
                let iname = idx_name(&tbl, &ix.columns);
                expand.push_str(&format!(
                    "CREATE {}INDEX IF NOT EXISTS {} ON {} ({});\n",
                    uniq,
                    iname,
                    tbl,
                    cols.join(", ")
                ));
            }
            expand.push('\n');
            continue;
        };

        // State enum evolution:
        //  - Stage 1 (Expand): widen CHECK to `old.states ∪ new.states` if any new state was added
        //  - Stage 2 (Backfill): remap rows in removed states -> parent mapped state (or new initial state)
        //  - Stage 3 (Contract): tighten CHECK to `new.states` using NOT VALID + VALIDATE CONSTRAINT
        if or.states != nr.states {
            let added: Vec<&String> = nr.states.iter().filter(|s| !or.states.contains(s)).collect();
            let removed: Vec<&String> = or.states.iter().filter(|s| !nr.states.contains(s)).collect();

            if !added.is_empty() {
                expand_ops += 1;
                let mut union_states = or.states.clone();
                for s in &added {
                    union_states.push((*s).clone());
                }
                let uq: Vec<String> = union_states.iter().map(|s| format!("'{}'", s)).collect();
                expand.push_str(&format!(
                    "-- Widen {}.state to accept both old and new states\n\
                     ALTER TABLE {} DROP CONSTRAINT IF EXISTS {}_state_check;\n\
                     ALTER TABLE {} ADD CONSTRAINT {}_state_check CHECK (state IN ({})) NOT VALID;\n\
                     ALTER TABLE {} VALIDATE CONSTRAINT {}_state_check;\n\n",
                    tbl, tbl, tbl, tbl, tbl, uq.join(", "), tbl, tbl
                ));
            }

            if !removed.is_empty() {
                let fallback = nr
                    .initial_state
                    .as_deref()
                    .or_else(|| nr.states.first().map(|s| s.as_str()))
                    .unwrap_or("Active");
                for rem in &removed {
                    backfill_ops += 1;
                    // Use `map ChildState -> ParentState` from old spec if present!
                    let target = or
                        .states
                        .iter()
                        .position(|s| s == *rem)
                        .and_then(|idx| or.state_parent_map.get(idx).copied().flatten())
                        .and_then(|pidx| or.states.get(pidx))
                        .filter(|ps| nr.states.contains(ps))
                        .map(|s| s.as_str())
                        .unwrap_or(fallback);
                    backfill.push_str(&format!(
                        "-- Remap removed state '{}.{}' -> '{}'\n\
                         UPDATE {} SET state = '{}' WHERE state = '{}';\n\n",
                        nr.name, rem, target, tbl, target, rem
                    ));
                }

                if !nr.states.is_empty() {
                    contract_ops += 1;
                    let nq: Vec<String> = nr.states.iter().map(|s| format!("'{}'", s)).collect();
                    contract.push_str(&format!(
                        "-- Tighten {}.state to new state set (zero-downtime NOT VALID + VALIDATE)\n\
                         ALTER TABLE {} DROP CONSTRAINT IF EXISTS {}_state_check;\n\
                         ALTER TABLE {} ADD CONSTRAINT {}_state_check CHECK (state IN ({})) NOT VALID;\n\
                         ALTER TABLE {} VALIDATE CONSTRAINT {}_state_check;\n\n",
                        tbl, tbl, tbl, tbl, tbl, nq.join(", "), tbl, tbl
                    ));
                }
            }
        }

        // Columns: added (Expand) / type-changed (3-stage shadow column!) / removed (Contract)
        for nf in &nr.fields {
            let col = to_snake(&nf.name);
            match or.fields.iter().find(|f| f.name == nf.name) {
                None => {
                    expand_ops += 1;
                    let pii = if nf.is_pii { " -- PII / SENSITIVE" } else { "" };
                    expand.push_str(&format!(
                        "ALTER TABLE {} ADD COLUMN IF NOT EXISTS {} {};{}\n",
                        tbl,
                        col,
                        sql_col_def(nf),
                        pii
                    ));
                }
                Some(of) if of.ty != nf.ty => {
                    // 3-stage zero-downtime column type migration via shadow column `<col>_v2`
                    let new_ty = sql_col_type_only(nf);
                    let shadow = format!("{}_v2", col);
                    expand_ops += 1;
                    expand.push_str(&format!(
                        "-- Type change on {}.{}: add shadow column '{}' (avoid table rewrite lock)\n\
                         ALTER TABLE {} ADD COLUMN IF NOT EXISTS {} {};\n\n",
                        tbl, col, shadow, tbl, shadow, new_ty
                    ));
                    backfill_ops += 1;
                    backfill.push_str(&format!(
                        "-- Backfill shadow column '{}.{}' from '{}'\n\
                         UPDATE {} SET {} = CAST({} AS {}) WHERE {} IS NULL;\n\n",
                        tbl, shadow, col, tbl, shadow, col, new_ty, shadow
                    ));
                    contract_ops += 1;
                    contract.push_str(&format!(
                        "-- Swap shadow column '{}.{}' into '{}'\n\
                         ALTER TABLE {} DROP COLUMN IF EXISTS {};\n\
                         ALTER TABLE {} RENAME COLUMN {} TO {};\n\n",
                        tbl, shadow, col, tbl, col, tbl, shadow, col
                    ));
                }
                _ => {}
            }
        }

        // Removed columns -> Stage 3 (Contract)
        for of in &or.fields {
            if !nr.fields.iter().any(|f| f.name == of.name) {
                let col = to_snake(&of.name);
                contract_ops += 1;
                contract.push_str(&format!(
                    "ALTER TABLE {} DROP COLUMN IF EXISTS {};\n",
                    tbl, col
                ));
            }
        }

        // Added indexes -> Stage 1 (Expand, CONCURRENTLY)
        for nix in &nr.indexes {
            let existed = or
                .indexes
                .iter()
                .any(|oix| oix.is_unique == nix.is_unique && oix.columns == nix.columns);
            if !existed {
                expand_ops += 1;
                let cols: Vec<String> = nix.columns.iter().map(|c| to_snake(c)).collect();
                let uniq = if nix.is_unique { "UNIQUE " } else { "" };
                let iname = idx_name(&tbl, &nix.columns);
                expand.push_str(&format!(
                    "CREATE {}INDEX CONCURRENTLY IF NOT EXISTS {} ON {} ({});\n",
                    uniq,
                    iname,
                    tbl,
                    cols.join(", ")
                ));
            }
        }

        // Dropped indexes -> Stage 3 (Contract, CONCURRENTLY)
        for oix in &or.indexes {
            let kept = nr
                .indexes
                .iter()
                .any(|nix| nix.is_unique == oix.is_unique && nix.columns == oix.columns);
            if !kept {
                contract_ops += 1;
                let iname = idx_name(&tbl, &oix.columns);
                contract.push_str(&format!(
                    "DROP INDEX CONCURRENTLY IF EXISTS {};\n",
                    iname
                ));
            }
        }
    }

    // 2. Removed Resources -> Stage 3 (Contract)
    for or in &old.resources {
        if !new.resources.iter().any(|r| r.name == or.name) {
            let tbl = to_snake(&or.name);
            contract_ops += 1;
            contract.push_str(&format!("DROP TABLE IF EXISTS {};\n", tbl));
        }
    }

    // 3. Infrastructure tables (idempotency_keys & outbox_events) -> Stage 1 (Expand)
    let old_idem = old.actions.iter().any(|a| a.idempotency_key.is_some())
        || old.events.iter().any(|e| e.idempotency_key.is_some());
    let new_idem = new.actions.iter().any(|a| a.idempotency_key.is_some())
        || new.events.iter().any(|e| e.idempotency_key.is_some());
    if !old_idem && new_idem {
        expand_ops += 1;
        expand.push_str(
            "\nCREATE TABLE IF NOT EXISTS idempotency_keys (\n\
             \x20   action_name TEXT NOT NULL,\n\
             \x20   idem_key    TEXT NOT NULL,\n\
             \x20   created_at  TIMESTAMPTZ NOT NULL DEFAULT NOW(),\n\
             \x20   PRIMARY KEY (action_name, idem_key)\n\
             );\n",
        );
    }

    if old.events.is_empty() && !new.events.is_empty() {
        expand_ops += 1;
        expand.push_str(
            "\nCREATE TABLE IF NOT EXISTS outbox_events (\n\
             \x20   id           BIGSERIAL PRIMARY KEY,\n\
             \x20   event_name   TEXT NOT NULL,\n\
             \x20   payload_json JSONB NOT NULL,\n\
             \x20   created_at   TIMESTAMPTZ NOT NULL DEFAULT NOW(),\n\
             \x20   published_at TIMESTAMPTZ\n\
             );\n\
             CREATE INDEX CONCURRENTLY IF NOT EXISTS idx_outbox_unpublished ON outbox_events (created_at) WHERE published_at IS NULL;\n",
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

fn change(kind: &'static str, subject: impl Into<String>, message: String) -> BreakingChange {
    BreakingChange {
        kind,
        subject: subject.into(),
        message,
    }
}

/// Type equality by name: `res_idx` depends on declaration order, which is not part of the contract.
fn same_type(a: &ValueType, b: &ValueType) -> bool {
    match (a, b) {
        (ValueType::Resource { name: na, .. }, ValueType::Resource { name: nb, .. }) => na == nb,
        _ => a == b,
    }
}

fn same_param_types(old: &[ParamDecl], new: &[ParamDecl]) -> bool {
    old.len() == new.len() && old.iter().zip(new).all(|(a, b)| same_type(&a.ty, &b.ty))
}

/// Calls pass arguments by position, so a parameter that kept its name but moved (`src, dst`
/// -> `dst, src`) silently swaps what existing callers pass, even when the types still match.
/// Only checked when the types match position by position; otherwise the signature change is
/// reported instead.
fn diff_param_order(what: &str, name: &str, old: &[ParamDecl], new: &[ParamDecl], out: &mut Vec<BreakingChange>) {
    if !same_param_types(old, new) {
        return;
    }
    let moved: Vec<String> = old
        .iter()
        .enumerate()
        .filter_map(|(i, p)| {
            let j = new.iter().position(|q| q._name == p._name)?;
            (j != i).then(|| format!("'{}' {} -> {}", p._name, i + 1, j + 1))
        })
        .collect();
    if !moved.is_empty() {
        out.push(change(
            "BREAKING_REORDERED_PARAMS",
            name,
            format!(
                "{} '{}' reordered its parameters ({}); existing callers pass arguments by position.",
                what,
                name,
                moved.join(", ")
            ),
        ));
    }
}

/// The state a new record starts in: the explicit `initial`, else the first declared state.
fn effective_initial_state(r: &ResourceDecl) -> Option<&String> {
    r.initial_state.as_ref().or(r.states.first())
}

fn same_columns_ignoring_order(a: &[String], b: &[String]) -> bool {
    a.len() == b.len() && a.iter().all(|c| b.contains(c))
}

/// A unique index keeps its guarantee only with exactly the same column set (adding a column
/// weakens uniqueness). A plain index keeps serving lookups if a new index starts with its columns.
fn index_still_covered(old_ix: &IndexDecl, new_indexes: &[IndexDecl]) -> bool {
    new_indexes.iter().any(|new_ix| {
        if old_ix.is_unique {
            new_ix.is_unique && same_columns_ignoring_order(&old_ix.columns, &new_ix.columns)
        } else {
            new_ix.columns.starts_with(&old_ix.columns)
        }
    })
}

/// A new unique index only constrains existing data if no old unique index already covered a
/// subset of its columns (uniqueness on fewer columns implies uniqueness on more).
fn uniqueness_already_enforced(new_ix: &IndexDecl, old_indexes: &[IndexDecl]) -> bool {
    old_indexes
        .iter()
        .any(|old_ix| old_ix.is_unique && old_ix.columns.iter().all(|c| new_ix.columns.contains(c)))
}

fn diff_resources(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    for or in &old.resources {
        let Some(nr) = new.resources.iter().find(|r| r.name == or.name) else {
            out.push(change("BREAKING_REMOVED_RESOURCE", &or.name, format!("Resource '{}' was removed.", or.name)));
            continue;
        };
        for st in &or.states {
            if !nr.states.contains(st) {
                out.push(change(
                    "BREAKING_REMOVED_STATE",
                    format!("{}.{}", or.name, st),
                    format!("State '{}' was removed from resource '{}'.", st, or.name),
                ));
            }
        }
        diff_state_maps(or, nr, out);
        if let Some(old_initial) = effective_initial_state(or) {
            let new_initial = effective_initial_state(nr);
            if new_initial != Some(old_initial) {
                out.push(change(
                    "BREAKING_CHANGED_INITIAL_STATE",
                    &or.name,
                    format!(
                        "Resource '{}' initial state changed from '{}' to '{}'.",
                        or.name,
                        old_initial,
                        new_initial.map_or("<none>", |s| s.as_str())
                    ),
                ));
            }
        }
        for of in &or.fields {
            match nr.fields.iter().find(|f| f.name == of.name) {
                None => out.push(change(
                    "BREAKING_REMOVED_FIELD",
                    format!("{}.{}", or.name, of.name),
                    format!("Field '{}.{}' was removed.", or.name, of.name),
                )),
                Some(nf) if !same_type(&nf.ty, &of.ty) => out.push(change(
                    "BREAKING_FIELD_TYPE_CHANGED",
                    format!("{}.{}", or.name, of.name),
                    format!("Field '{}.{}' changed type.", or.name, of.name),
                )),
                // Unmarking turns off the PII egress checks for the field: a privacy regression.
                Some(nf) if of.is_pii && !nf.is_pii => out.push(change(
                    "BREAKING_REMOVED_PII",
                    format!("{}.{}", or.name, of.name),
                    format!(
                        "Field '{}.{}' is no longer marked `pii`; PII egress checks no longer cover it.",
                        or.name, of.name
                    ),
                )),
                _ => {}
            }
        }
        for nix in &nr.indexes {
            if nix.is_unique && !uniqueness_already_enforced(nix, &or.indexes) {
                out.push(change(
                    "BREAKING_ADDED_UNIQUE_INDEX",
                    &or.name,
                    format!(
                        "unique index ({}) on '{}' is new; existing rows may violate it.",
                        nix.columns.join(", "),
                        or.name
                    ),
                ));
            }
        }
        for oix in &or.indexes {
            if !index_still_covered(oix, &nr.indexes) {
                out.push(change(
                    "BREAKING_DROPPED_INDEX",
                    &or.name,
                    format!(
                        "{}index ({}) on '{}' was dropped or is no longer covered.",
                        if oix.is_unique { "unique " } else { "" },
                        oix.columns.join(", "),
                        or.name
                    ),
                ));
            }
        }
    }
}

/// The parent state a refined state maps to (`map Child -> Parent`), by name.
fn mapped_parent<'r>(r: &'r ResourceDecl, state: &str) -> Option<&'r str> {
    let idx = r.states.iter().position(|s| s == state)?;
    r.state_parent_map.get(idx).copied().flatten().map(|p| r.states[p].as_str())
}

/// `a.state == Parent` also matches every child state mapped to `Parent`, so re-mapping a
/// state changes which rows every rule, permission and flow condition about `Parent` applies to.
fn diff_state_maps(or: &ResourceDecl, nr: &ResourceDecl, out: &mut Vec<BreakingChange>) {
    for state in or.states.iter().filter(|s| nr.states.contains(s)) {
        let (old_parent, new_parent) = (mapped_parent(or, state), mapped_parent(nr, state));
        if old_parent != new_parent {
            out.push(change(
                "BREAKING_CHANGED_STATE_MAP",
                format!("{}.{}", or.name, state),
                format!(
                    "State '{}.{}' changed its refinement map ('{}' -> '{}').",
                    or.name,
                    state,
                    old_parent.unwrap_or("<none>"),
                    new_parent.unwrap_or("<none>")
                ),
            ));
        }
    }
}

/// Names of the groups `group_idx` is in (itself and all ancestors) under `spec`'s hierarchy.
fn groups_containing_group(spec: &Spec, group_idx: usize) -> Vec<&str> {
    (0..spec.groups.len())
        .filter(|&g| spec.group_closure[group_idx][g])
        .map(|g| spec.groups[g].name.as_str())
        .collect()
}

/// Names of the groups a system is in, directly or through the group hierarchy.
fn groups_containing_system<'s>(spec: &'s Spec, system: &SystemDecl) -> Vec<&'s str> {
    let mut names: Vec<&str> = system.group_idxs.iter().flat_map(|&g| groups_containing_group(spec, g)).collect();
    names.sort();
    names.dedup();
    names
}

/// Removing a group, a group parent or a system's group membership revokes access for every
/// permission that checks the lost group, even if no permission text changed.
fn diff_access_hierarchy(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    for (old_idx, group) in old.groups.iter().enumerate() {
        let Some(new_idx) = new.groups.iter().position(|g| g.name == group.name) else {
            out.push(change("BREAKING_REMOVED_GROUP", &group.name, format!("Group '{}' was removed.", group.name)));
            continue;
        };
        let now_in = groups_containing_group(new, new_idx);
        for ancestor in groups_containing_group(old, old_idx) {
            if !now_in.contains(&ancestor) && new.groups.iter().any(|g| g.name == ancestor) {
                out.push(change(
                    "BREAKING_REMOVED_GROUP_PARENT",
                    &group.name,
                    format!("Members of group '{}' are no longer in group '{}'.", group.name, ancestor),
                ));
            }
        }
    }
    for system in &old.systems {
        let Some(new_system) = new.systems.iter().find(|s| s.name == system.name) else {
            out.push(change("BREAKING_REMOVED_SYSTEM", &system.name, format!("System '{}' was removed.", system.name)));
            continue;
        };
        let now_in = groups_containing_system(new, new_system);
        for group in groups_containing_system(old, system) {
            if !now_in.contains(&group) {
                out.push(change(
                    "BREAKING_REMOVED_SYSTEM_GROUP",
                    &system.name,
                    format!("System '{}' is no longer in group '{}'.", system.name, group),
                ));
            }
        }
    }
}

/// The group whose members the PII egress and confused-deputy checks trust
/// (`summary::is_external_system`, `verify_confused_deputy`).
const INTERNAL_SYSTEM_GROUP: &str = "InternalSystem";

/// The staff group the confused-deputy check exempts: the first group named `Staff` or `Admin`,
/// as the verifier picks it.
fn staff_group(spec: &Spec) -> Option<&str> {
    spec.groups.iter().map(|g| g.name.as_str()).find(|&name| name == "Staff" || name == "Admin")
}

/// Is `system` inside the `InternalSystem` group? Without such a group every system is external.
fn is_internal_system(spec: &Spec, system: &SystemDecl) -> bool {
    groups_containing_system(spec, system).contains(&INTERNAL_SYSTEM_GROUP)
}

/// The groups among the ones the verifier exempts from the confused-deputy check (the staff
/// group and `InternalSystem`) that contain group `group_idx`.
fn exempting_groups_containing(spec: &Spec, group_idx: usize) -> Vec<&str> {
    let exempting = [staff_group(spec), Some(INTERNAL_SYSTEM_GROUP)];
    groups_containing_group(spec, group_idx)
        .into_iter()
        .filter(|g| exempting.contains(&Some(*g)))
        .collect()
}

/// Gaining a group membership only widens access, except for the groups the verifier trusts
/// by name: a system that joins `InternalSystem` (or every system the spec puts there when it
/// adds the group: without it all systems are external) is no longer covered by PII_EGRESS,
/// and a group placed under the staff group or `InternalSystem` exempts its members from
/// CONFUSED_DEPUTY. Both silently switch a privacy or authority check off, like unmarking a
/// `pii` field.
fn diff_privileged_memberships(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    for system in &old.systems {
        let Some(new_system) = new.systems.iter().find(|s| s.name == system.name) else { continue };
        if !is_internal_system(old, system) && is_internal_system(new, new_system) {
            out.push(change(
                "BREAKING_WEAKENED_PII_EGRESS",
                &system.name,
                format!(
                    "System '{}' is now in group '{}'; PII egress checks no longer cover what is passed to it.",
                    system.name, INTERNAL_SYSTEM_GROUP
                ),
            ));
        }
    }
    for (old_idx, group) in old.groups.iter().enumerate() {
        let Some(new_idx) = new.groups.iter().position(|g| g.name == group.name) else { continue };
        let exempt_before = exempting_groups_containing(old, old_idx);
        for exempting in exempting_groups_containing(new, new_idx) {
            if !exempt_before.contains(&exempting) {
                out.push(change(
                    "BREAKING_WEAKENED_CONFUSED_DEPUTY",
                    &group.name,
                    format!(
                        "Members of group '{}' are now in group '{}'; confused-deputy checks no longer cover them.",
                        group.name, exempting
                    ),
                ));
            }
        }
    }
}

fn diff_actions(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    for oa in &old.actions {
        let Some(na) = new.actions.iter().find(|a| a.name == oa.name) else {
            out.push(change("BREAKING_REMOVED_ACTION", &oa.name, format!("Action '{}' was removed.", oa.name)));
            continue;
        };
        let same_return = match (&oa.return_type, &na.return_type) {
            (Some(a), Some(b)) => same_type(a, b),
            (a, b) => a.is_none() && b.is_none(),
        };
        if !same_param_types(&oa.params, &na.params) || !same_return {
            out.push(change(
                "BREAKING_CHANGED_SIGNATURE",
                &oa.name,
                format!("Action '{}' parameter list or return type changed.", oa.name),
            ));
        }
        diff_param_order("Action", &oa.name, &oa.params, &na.params, out);
        if oa.idempotent && !na.idempotent {
            out.push(change(
                "BREAKING_WEAKENED_IDEMPOTENCY",
                &oa.name,
                format!("Action '{}' lost its `idempotent` guarantee.", oa.name),
            ));
        } else if oa.idempotency_key.is_some() && na.idempotency_key != oa.idempotency_key {
            out.push(change(
                "BREAKING_WEAKENED_IDEMPOTENCY",
                &oa.name,
                format!(
                    "Action '{}' changed or removed its idempotency key ({:?} -> {:?}).",
                    oa.name, oa.idempotency_key, na.idempotency_key
                ),
            ));
        }
        diff_serialization("Action", &oa.name, &oa.distributed_lock, &na.distributed_lock, out);
        match (oa.timeout_ms, na.timeout_ms) {
            (Some(ot), Some(nt)) if nt < ot => out.push(change(
                "BREAKING_TIGHTENED_TIMEOUT",
                &oa.name,
                format!("Action '{}' timeout tightened from {}ms to {}ms.", oa.name, ot, nt),
            )),
            (None, Some(nt)) => out.push(change(
                "BREAKING_TIGHTENED_TIMEOUT",
                &oa.name,
                format!("Action '{}' gained a {}ms timeout (previously unbounded).", oa.name, nt),
            )),
            _ => {}
        }
        diff_outcomes(oa, na, out);
        diff_caller_faults(oa, na, out);
    }
}

/// Faults a caller of `action` must handle: those it can raise in this view, unless it is
/// `best_effort` (its failures never reach callers). Mirrors UNHANDLED_CALLEE_FAULT.
fn faults_callers_handle(action: &ActionDecl) -> &[String] {
    if action.best_effort {
        &[]
    } else {
        &action.required_faults
    }
}

/// A fault callers did not have to handle before (the action dropped `best_effort`, or a
/// layer made it raise a new fault) breaks every caller without an `on <Fault>` branch.
fn diff_caller_faults(oa: &ActionDecl, na: &ActionDecl, out: &mut Vec<BreakingChange>) {
    let old_faults = faults_callers_handle(oa);
    for fault in faults_callers_handle(na).iter().filter(|f| !old_faults.contains(f)) {
        let cause = if oa.best_effort && !na.best_effort && oa.required_faults.contains(fault) {
            "is no longer `best_effort`".to_string()
        } else {
            format!("now raises fault '{}'", fault)
        };
        out.push(change(
            "BREAKING_ADDED_CALLER_FAULT",
            &oa.name,
            format!("Action '{}' {}; its callers must now handle `on {}`.", oa.name, cause, fault),
        ));
    }
}

/// Removed outcomes break callers that rely on them; new error outcomes reach callers that
/// do not handle them.
fn diff_outcomes(oa: &ActionDecl, na: &ActionDecl, out: &mut Vec<BreakingChange>) {
    let has_branch = |action: &ActionDecl, b: &Branch| {
        action
            .branches
            .iter()
            .any(|other| other.category == b.category && other.subcode == b.subcode)
    };
    for ob in &oa.branches {
        if !has_branch(na, ob) {
            out.push(change(
                "BREAKING_REMOVED_OUTCOME",
                &oa.name,
                format!("Outcome `on {}` was removed from action '{}'.", ob.category.as_str(), oa.name),
            ));
        }
    }
    for nb in &na.branches {
        if nb.category != ErrorCategory::Ok && !has_branch(oa, nb) {
            out.push(change(
                "BREAKING_ADDED_ERROR_OUTCOME",
                &oa.name,
                format!(
                    "Action '{}' gained error outcome `on {}` that existing callers do not handle.",
                    oa.name,
                    nb.category.as_str()
                ),
            ));
        }
    }
}

/// Losing the cross-process lock, or renaming it (old and new code no longer exclude each
/// other during a rolling deploy), both weaken serialization.
fn diff_serialization(
    what: &str,
    name: &str,
    old_lock: &Option<String>,
    new_lock: &Option<String>,
    out: &mut Vec<BreakingChange>,
) {
    let Some(old_lock) = old_lock else { return };
    let message = match new_lock {
        None => format!("{} '{}' lost its `serialized` cross-process lock.", what, name),
        Some(new_lock) if new_lock != old_lock => format!(
            "{} '{}' changed its `serialized` lock name ('{}' -> '{}').",
            what, name, old_lock, new_lock
        ),
        Some(_) => return,
    };
    out.push(change("BREAKING_WEAKENED_SERIALIZATION", name, message));
}

/// A liveness declaration promises that rows leave a state. It is kept when some new
/// declaration (of any name) promises the same or more: same resource and source state, and
/// only targets the old one allowed.
fn diff_liveness(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    for ol in &old.liveness {
        let kept = new.liveness.iter().any(|nl| {
            nl.res_name == ol.res_name
                && nl.from_state == ol.from_state
                && nl.target_states.iter().all(|t| ol.target_states.contains(t))
        });
        if kept {
            continue;
        }
        let promise = format!("{}: {} ~> {}", ol.res_name, ol.from_state, ol.target_states.join(" | "));
        let (kind, message) = match new.liveness.iter().any(|nl| nl.name == ol.name) {
            true => ("BREAKING_WEAKENED_LIVENESS", format!("Liveness '{}' no longer guarantees `{}`.", ol.name, promise)),
            false => ("BREAKING_REMOVED_LIVENESS", format!("Liveness '{}' (`{}`) was removed.", ol.name, promise)),
        };
        out.push(change(kind, &ol.name, message));
    }
}

fn diff_events(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    for oe in &old.events {
        let Some(ne) = new.events.iter().find(|e| e.name == oe.name) else {
            out.push(change("BREAKING_REMOVED_EVENT", &oe.name, format!("Event '{}' was removed.", oe.name)));
            continue;
        };
        if !same_param_types(&oe.params, &ne.params) {
            out.push(change(
                "BREAKING_CHANGED_SIGNATURE",
                &oe.name,
                format!("Event '{}' parameter list changed.", oe.name),
            ));
        }
        diff_param_order("Event", &oe.name, &oe.params, &ne.params, out);
        if oe.idempotent && !ne.idempotent {
            out.push(change(
                "BREAKING_WEAKENED_IDEMPOTENCY",
                &oe.name,
                format!("Event '{}' lost its `idempotent` guarantee.", oe.name),
            ));
        } else if oe.idempotency_key.is_some() && ne.idempotency_key != oe.idempotency_key {
            out.push(change(
                "BREAKING_WEAKENED_IDEMPOTENCY",
                &oe.name,
                format!(
                    "Event '{}' changed or removed its idempotency key ({:?} -> {:?}).",
                    oe.name, oe.idempotency_key, ne.idempotency_key
                ),
            ));
        }
        diff_serialization("Event", &oe.name, &oe.distributed_lock, &ne.distributed_lock, out);
    }
}

/// Rules and permissions are constraints: a change breaks compatibility when it rejects data or
/// callers the old spec accepted. Removing one is the same as loosening it to `true` (accepts
/// more), so it is never breaking by itself; for permissions the remaining alternatives of the
/// action are compared as a whole, so removing one of several can still be a tightening.
/// Rule and permission names are not part of the contract (renames are not reported).
/// Removing or retyping a relation breaks every expression using it.
fn diff_named_declarations(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    diff_tightened_rules(old, new, out);
    diff_tightened_permissions(old, new, out);
    for rel in &old.relations {
        match new.relations.iter().find(|r| r.name == rel.name) {
            None => out.push(change(
                "BREAKING_REMOVED_RELATION",
                &rel.name,
                format!("Relation '{}' was removed.", rel.name),
            )),
            Some(nr) if !same_type(&rel.left_type, &nr.left_type) || !same_type(&rel.right_type, &nr.right_type) => {
                out.push(change(
                    "BREAKING_CHANGED_SIGNATURE",
                    &rel.name,
                    format!("Relation '{}' changed its argument types.", rel.name),
                ))
            }
            _ => {}
        }
    }
}

/// A new or changed rule may reject data that the old rules accepted. It is safe only when the
/// old rules imply it; an unchanged rule (same text up to bound-variable names as some old rule
/// of any name, so renames count, and nothing the text refers to changed meaning, including
/// the states its state comparisons match in this layer view) is skipped.
fn diff_tightened_rules(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    for rule in &new.rules {
        let old_rule = old.rules.iter().find(|r| r.name == rule.name);
        let same_text_as_old = |text_of: &dyn Fn(&Spec, &Expr) -> String| {
            let text = text_of(new, &rule.body);
            old.rules.iter().any(|o| text_of(old, &o.body) == text)
        };
        let same_syntax = same_text_as_old(&|_, body| canonical_text(Rendering::Syntax, body, &[]));
        let same_meaning = same_text_as_old(&|spec, body| canonical_text(Rendering::Meaning(spec), body, &[]));
        if same_meaning && referenced_names_unchanged(old, new, &[&rule.body]) {
            continue;
        }
        let (kind, what) = match old_rule {
            _ if same_syntax => (
                "BREAKING_TIGHTENED_RULE",
                "means something else (a state, group, system or layer it uses changed)",
            ),
            None => ("BREAKING_ADDED_RULE", "is new"),
            Some(_) => ("BREAKING_TIGHTENED_RULE", "changed"),
        };
        let reason = match rules_imply(old, new, &rule.body) {
            Implication::Proven => continue,
            Implication::Refuted => "existing data valid under the old rules can violate it",
            Implication::Unproven => "could not prove the old rules imply it, so existing data may violate it",
        };
        out.push(change(kind, &rule.name, format!("Business rule '{}' {}; {}.", rule.name, what, reason)));
    }
}

/// Permissions of one action are alternatives; changing them breaks callers unless everyone
/// the old permissions admitted is still admitted.
fn diff_tightened_permissions(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    for old_action in &old.actions {
        let Some(new_action) = new.actions.iter().find(|a| a.name == old_action.name) else {
            continue;
        };
        if !same_param_types(&old_action.params, &new_action.params) {
            continue; // reported as BREAKING_CHANGED_SIGNATURE
        }
        let old_perms = permissions_of(old, &old_action.name);
        let new_perms = permissions_of(new, &old_action.name);
        let texts = |spec: &Spec, perms: &[&PermissionDecl]| {
            let mut texts: Vec<String> = perms.iter().map(|p| permission_text(Rendering::Meaning(spec), p)).collect();
            texts.sort();
            texts
        };
        let new_bodies: Vec<&Expr> = new_perms.iter().map(|p| &p.body).collect();
        if texts(old, &old_perms) == texts(new, &new_perms) && referenced_names_unchanged(old, new, &new_bodies) {
            continue;
        }
        let reason = match permissions_imply(old, new, old_action, &old_perms, &new_perms) {
            Implication::Proven => continue,
            Implication::Refuted => "some callers the old permissions allowed are now rejected",
            Implication::Unproven => "could not prove every caller the old permissions allowed is still allowed",
        };
        out.push(change(
            "BREAKING_TIGHTENED_PERMISSION",
            &old_action.name,
            format!("Permissions of action '{}' changed; {}.", old_action.name, reason),
        ));
    }
}

/// Resources, groups and systems an expression refers to by name.
#[derive(Default)]
struct ReferencedNames {
    resources: Vec<String>,
    groups: Vec<String>,
    systems: Vec<String>,
}

fn collect_referenced_names(spec: &Spec, e: &Expr, names: &mut ReferencedNames) {
    let push = |list: &mut Vec<String>, name: &str| {
        if !list.iter().any(|n| n == name) {
            list.push(name.to_string());
        }
    };
    match &e.kind {
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) => {}
        ExprKind::Ident { state_res_idx, system_idx, name, .. } => {
            if let Some(r) = state_res_idx.and_then(|r| spec.resources.get(r)) {
                push(&mut names.resources, &r.name);
            }
            if system_idx.is_some() {
                push(&mut names.systems, name);
            }
        }
        ExprKind::Field { target, res_idx, .. } => {
            if let Some(r) = res_idx.and_then(|r| spec.resources.get(r)) {
                push(&mut names.resources, &r.name);
            }
            collect_referenced_names(spec, target, names);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_referenced_names(spec, arg0, names);
            collect_referenced_names(spec, arg1, names);
        }
        ExprKind::InGroup { actor, group_name, .. } => {
            push(&mut names.groups, group_name);
            collect_referenced_names(spec, actor, names);
        }
        ExprKind::Unary { operand, .. } => collect_referenced_names(spec, operand, names),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_referenced_names(spec, lhs, names);
            collect_referenced_names(spec, rhs, names);
        }
        ExprKind::Quant { res_name, body, .. } => {
            push(&mut names.resources, res_name);
            collect_referenced_names(spec, body, names);
        }
    }
}

/// A resource's states with their refinement parents: what `x.state == S` means.
fn state_meaning(spec: &Spec, res_name: &str) -> Option<Vec<(String, Option<String>)>> {
    let r = spec.resources.iter().find(|r| r.name == res_name)?;
    let mut states: Vec<(String, Option<String>)> =
        r.states.iter().map(|s| (s.clone(), mapped_parent(r, s).map(str::to_string))).collect();
    states.sort();
    Some(states)
}

/// Who is in a group: its descendant groups and the systems inside it.
fn group_meaning<'s>(spec: &'s Spec, group_name: &str) -> Option<(Vec<&'s str>, Vec<&'s str>)> {
    let g = spec.groups.iter().position(|x| x.name == group_name)?;
    let mut groups: Vec<&str> =
        (0..spec.groups.len()).filter(|&d| spec.group_closure[d][g]).map(|d| spec.groups[d].name.as_str()).collect();
    let mut systems: Vec<&str> = spec
        .systems
        .iter()
        .filter(|s| s.group_idxs.iter().any(|&d| spec.group_closure[d][g]))
        .map(|s| s.name.as_str())
        .collect();
    groups.sort();
    systems.sort();
    Some((groups, systems))
}

/// Equal text only means an equal predicate if every name it uses still means the same thing:
/// same states and refinement maps for resources, same members for groups, same group
/// memberships for systems.
fn referenced_names_unchanged(old: &Spec, new: &Spec, bodies: &[&Expr]) -> bool {
    let mut names = ReferencedNames::default();
    for body in bodies {
        collect_referenced_names(new, body, &mut names);
    }
    let system_meaning = |spec: &Spec, name: &str| {
        spec.systems.iter().find(|s| s.name == name).map(|s| {
            groups_containing_system(spec, s).into_iter().map(str::to_string).collect::<Vec<_>>()
        })
    };
    names.resources.iter().all(|r| state_meaning(old, r) == state_meaning(new, r))
        && names.groups.iter().all(|g| group_meaning(old, g) == group_meaning(new, g))
        && names.systems.iter().all(|s| system_meaning(old, s) == system_meaning(new, s))
}

fn permissions_of<'s>(spec: &'s Spec, action_name: &str) -> Vec<&'s PermissionDecl> {
    spec.permissions.iter().filter(|p| p.action_name == action_name).collect()
}

fn permission_text(rendering: Rendering, perm: &PermissionDecl) -> String {
    let positional: Vec<(String, String)> =
        perm.param_names.iter().enumerate().map(|(i, n)| (n.clone(), format!("${i}"))).collect();
    canonical_text(rendering, &perm.body, &positional)
}

/// How `canonical_text` renders state constants.
#[derive(Clone, Copy)]
enum Rendering<'s> {
    /// As written (`Frozen`): equal text means the same source.
    Syntax,
    /// With the states a comparison against the constant matches in the given resolved spec
    /// (`Frozen[Frozen|Overdrawn]`). Which child states `x.state == Frozen` also matches depends
    /// on the layer the comparison is written in and the layers the child states are declared
    /// in, so moving a rule, permission or refined state to another layer changes this text.
    Meaning(&'s Spec),
}

/// Source-like rendering of an expression that ignores locations, resolved indices, and the
/// names of bound variables (`renames` maps them to positional placeholders), so equal text
/// (with `Rendering::Meaning`) means the same predicate.
fn canonical_text(rendering: Rendering, e: &Expr, renames: &[(String, String)]) -> String {
    let text = |e: &Expr| canonical_text(rendering, e, renames);
    match &e.kind {
        ExprKind::IntLit(n) => n.to_string(),
        ExprKind::BoolLit(b) => b.to_string(),
        ExprKind::Ident { name, state_res_idx: Some(ridx), state_val_idx: Some(target), .. } => {
            let Rendering::Meaning(spec) = rendering else { return name.clone() };
            let res = &spec.resources[*ridx];
            let mut matched: Vec<&str> = implication::states_matched_by(spec, *ridx, *target, e.origin_layer)
                .into_iter()
                .map(|s| res.states[s].as_str())
                .collect();
            matched.sort();
            format!("{}[{}]", name, matched.join("|"))
        }
        ExprKind::Ident { name, .. } => {
            renames.iter().rev().find(|(n, _)| n == name).map_or_else(|| name.clone(), |(_, r)| r.clone())
        }
        ExprKind::Field { target, field, .. } => format!("{}.{}", text(target), field),
        ExprKind::RelCall { name, arg0, arg1, .. } => format!("{}({}, {})", name, text(arg0), text(arg1)),
        ExprKind::InGroup { actor, group_name, .. } => format!("({} in {})", text(actor), group_name),
        ExprKind::Unary { op, operand } => format!("({:?} {})", op, text(operand)),
        ExprKind::Binary { op, lhs, rhs } => format!("({} {:?} {})", text(lhs), op, text(rhs)),
        ExprKind::Quant { is_forall, var_name, res_name, body, .. } => {
            let mut inner = renames.to_vec();
            let placeholder = format!("$q{}", renames.len());
            inner.push((var_name.clone(), placeholder.clone()));
            let quantifier = if *is_forall { "forall" } else { "exists" };
            format!("({} {}: {} => {})", quantifier, placeholder, res_name, canonical_text(rendering, body, &inner))
        }
    }
}
