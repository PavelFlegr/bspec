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
    diff_named_declarations(old, new, &mut out);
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
        if oe.idempotent && !ne.idempotent {
            out.push(change(
                "BREAKING_WEAKENED_IDEMPOTENCY",
                &oe.name,
                format!("Event '{}' lost its `idempotent` guarantee.", oe.name),
            ));
        }
        diff_serialization("Event", &oe.name, &oe.distributed_lock, &ne.distributed_lock, out);
    }
}

/// Removing a rule or permission silently drops a guarantee or an access check;
/// removing or retyping a relation breaks every expression using it.
fn diff_named_declarations(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    diff_tightened_rules(old, new, out);
    diff_tightened_permissions(old, new, out);
    for rule in &old.rules {
        if !new.rules.iter().any(|r| r.name == rule.name) {
            out.push(change(
                "BREAKING_REMOVED_RULE",
                &rule.name,
                format!("Business rule '{}' was removed.", rule.name),
            ));
        }
    }
    for perm in &old.permissions {
        if !new.permissions.iter().any(|p| p.name == perm.name) {
            out.push(change(
                "BREAKING_REMOVED_PERMISSION",
                &perm.name,
                format!("Permission '{}' on action '{}' was removed.", perm.name, perm.action_name),
            ));
        }
    }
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
/// old rules imply it; an unchanged rule (same text up to bound-variable names) is skipped.
fn diff_tightened_rules(old: &Spec, new: &Spec, out: &mut Vec<BreakingChange>) {
    for rule in &new.rules {
        let old_rule = old.rules.iter().find(|r| r.name == rule.name);
        if old_rule.is_some_and(|o| canonical_text(&o.body, &[]) == canonical_text(&rule.body, &[])) {
            continue;
        }
        let (kind, what) = match old_rule {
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
        let texts = |perms: &[&PermissionDecl]| {
            let mut texts: Vec<String> = perms.iter().map(|p| permission_text(p)).collect();
            texts.sort();
            texts
        };
        if texts(&old_perms) == texts(&new_perms) {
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

fn permissions_of<'s>(spec: &'s Spec, action_name: &str) -> Vec<&'s PermissionDecl> {
    spec.permissions.iter().filter(|p| p.action_name == action_name).collect()
}

fn permission_text(perm: &PermissionDecl) -> String {
    let positional: Vec<(String, String)> =
        perm.param_names.iter().enumerate().map(|(i, n)| (n.clone(), format!("${i}"))).collect();
    canonical_text(&perm.body, &positional)
}

/// Source-like rendering of an expression that ignores locations, resolved indices, and the
/// names of bound variables (`renames` maps them to positional placeholders), so equal text
/// means the same predicate.
fn canonical_text(e: &Expr, renames: &[(String, String)]) -> String {
    let text = |e: &Expr| canonical_text(e, renames);
    match &e.kind {
        ExprKind::IntLit(n) => n.to_string(),
        ExprKind::BoolLit(b) => b.to_string(),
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
            format!("({} {}: {} => {})", quantifier, placeholder, res_name, canonical_text(body, &inner))
        }
    }
}
