use crate::ast::*;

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
