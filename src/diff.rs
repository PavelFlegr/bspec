use crate::ast::*;

#[derive(Debug, Clone)]
pub struct BreakingChange {
    pub kind: &'static str,
    pub subject: String,
    pub message: String,
}

/// Compares two resolved specs (`old` vs `new`) and reports breaking contract/schema changes.
pub fn diff_specs(old: &Spec, new: &Spec) -> Vec<BreakingChange> {
    let mut out = Vec::new();

    // 1. Resources: removed resources, states, fields, or uncovered indexes
    for or in &old.resources {
        let Some(nr) = new.resources.iter().find(|r| r.name == or.name) else {
            out.push(BreakingChange {
                kind: "BREAKING_REMOVED_RESOURCE",
                subject: or.name.clone(),
                message: format!("Resource '{}' was removed.", or.name),
            });
            continue;
        };
        for st in &or.states {
            if !nr.states.contains(st) {
                out.push(BreakingChange {
                    kind: "BREAKING_REMOVED_STATE",
                    subject: format!("{}.{}", or.name, st),
                    message: format!("State '{}' was removed from resource '{}'.", st, or.name),
                });
            }
        }
        for of in &or.fields {
            match nr.fields.iter().find(|f| f.name == of.name) {
                None => out.push(BreakingChange {
                    kind: "BREAKING_REMOVED_FIELD",
                    subject: format!("{}.{}", or.name, of.name),
                    message: format!("Field '{}.{}' was removed.", or.name, of.name),
                }),
                Some(nf) if nf.ty != of.ty => out.push(BreakingChange {
                    kind: "BREAKING_FIELD_TYPE_CHANGED",
                    subject: format!("{}.{}", or.name, of.name),
                    message: format!("Field '{}.{}' changed type.", or.name, of.name),
                }),
                _ => {}
            }
        }
        for oix in &or.indexes {
            let still_covered = nr.indexes.iter().any(|nix| {
                (!oix.is_unique || nix.is_unique)
                    && nix.columns.len() >= oix.columns.len()
                    && nix.columns.starts_with(&oix.columns)
            });
            if !still_covered {
                out.push(BreakingChange {
                    kind: "BREAKING_DROPPED_INDEX",
                    subject: or.name.clone(),
                    message: format!(
                        "{}index ({}) on '{}' was dropped or is no longer covered.",
                        if oix.is_unique { "unique " } else { "" },
                        oix.columns.join(", "),
                        or.name
                    ),
                });
            }
        }
    }

    // 2. Actions: removed actions, signature changes, weakened idempotency/serialization, removed outcomes, tightened timeouts
    for oa in &old.actions {
        let Some(na) = new.actions.iter().find(|a| a.name == oa.name) else {
            out.push(BreakingChange {
                kind: "BREAKING_REMOVED_ACTION",
                subject: oa.name.clone(),
                message: format!("Action '{}' was removed.", oa.name),
            });
            continue;
        };
        if oa.params.len() != na.params.len()
            || oa.params.iter().zip(na.params.iter()).any(|(a, b)| a.ty != b.ty)
            || oa.return_type != na.return_type
        {
            out.push(BreakingChange {
                kind: "BREAKING_CHANGED_SIGNATURE",
                subject: oa.name.clone(),
                message: format!("Action '{}' parameter list or return type changed.", oa.name),
            });
        }
        if oa.idempotent && !na.idempotent {
            out.push(BreakingChange {
                kind: "BREAKING_WEAKENED_IDEMPOTENCY",
                subject: oa.name.clone(),
                message: format!("Action '{}' lost its `idempotent` guarantee.", oa.name),
            });
        } else if oa.idempotency_key.is_some() && na.idempotency_key != oa.idempotency_key {
            out.push(BreakingChange {
                kind: "BREAKING_WEAKENED_IDEMPOTENCY",
                subject: oa.name.clone(),
                message: format!(
                    "Action '{}' changed or removed its idempotency key ({:?} -> {:?}).",
                    oa.name, oa.idempotency_key, na.idempotency_key
                ),
            });
        }
        if oa.distributed_lock.is_some() && na.distributed_lock.is_none() {
            out.push(BreakingChange {
                kind: "BREAKING_WEAKENED_SERIALIZATION",
                subject: oa.name.clone(),
                message: format!("Action '{}' lost its `serialized` cross-process lock.", oa.name),
            });
        }
        if let (Some(ot), Some(nt)) = (oa.timeout_ms, na.timeout_ms) {
            if nt < ot {
                out.push(BreakingChange {
                    kind: "BREAKING_TIGHTENED_TIMEOUT",
                    subject: oa.name.clone(),
                    message: format!("Action '{}' timeout tightened from {}ms to {}ms.", oa.name, ot, nt),
                });
            }
        }
        for ob in &oa.branches {
            let kept = na
                .branches
                .iter()
                .any(|nb| nb.category == ob.category && nb.subcode == ob.subcode);
            if !kept {
                out.push(BreakingChange {
                    kind: "BREAKING_REMOVED_OUTCOME",
                    subject: oa.name.clone(),
                    message: format!(
                        "Outcome `on {}` was removed from action '{}'.",
                        ob.category.as_str(),
                        oa.name
                    ),
                });
            }
        }
    }

    // 3. Events: removed events or weakened idempotency
    for oe in &old.events {
        let Some(ne) = new.events.iter().find(|e| e.name == oe.name) else {
            out.push(BreakingChange {
                kind: "BREAKING_REMOVED_EVENT",
                subject: oe.name.clone(),
                message: format!("Event '{}' was removed.", oe.name),
            });
            continue;
        };
        if oe.idempotent && !ne.idempotent {
            out.push(BreakingChange {
                kind: "BREAKING_WEAKENED_IDEMPOTENCY",
                subject: oe.name.clone(),
                message: format!("Event '{}' lost its `idempotent` guarantee.", oe.name),
            });
        }
    }

    out
}
