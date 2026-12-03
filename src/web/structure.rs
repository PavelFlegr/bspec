//! The structure check of writes: an edit through the API is rolled back if it leaves a
//! layer view unparsable or unresolvable (e.g. a layer refining itself, or a `map` on a base
//! resource). Such a write would break verification of every layer, not just report a
//! finding. A view that was already broken stays editable so it can be repaired.
//!
//! On a large spec (64 layers, 800 KB) re-rendering the spec twice and resolving all 64 views
//! for every write held the DB thread for seconds. So the spec is rendered once per write
//! (the "before" rendering is the state snapshot reads already made), and only the views a
//! write can affect are resolved: those of the layers whose rendering changed, and of their
//! descendants.

use std::collections::{HashMap, HashSet};

use crate::db::{self, Db, LayerRow, ViewCheck};

/// Every layer's row and rendered source, in rendering order.
pub struct RenderedLayers {
    pub layers: Vec<LayerRow>,
    pub sources: Vec<String>,
}

impl RenderedLayers {
    pub fn read(db: &Db) -> Result<Self, String> {
        let layers = db.load_layers()?;
        let sources = layers.iter().map(|l| db.render_layer_bspec(l)).collect::<Result<Vec<_>, _>>()?;
        Ok(RenderedLayers { layers, sources })
    }

    /// The whole spec, as `Db::render_all_bspec` renders it.
    pub fn source(&self) -> String {
        self.sources.concat()
    }

    fn source_by_name(&self) -> HashMap<&str, &str> {
        self.layers.iter().map(|l| l.name.as_str()).zip(self.sources.iter().map(String::as_str)).collect()
    }

    /// The layers whose views depend on a layer named in `changed`: those layers and their
    /// descendants. A parent that does not exist (any more) is still followed by name, so the
    /// children of a deleted or renamed layer count as affected.
    fn views_depending_on(&self, changed: &HashSet<String>) -> Vec<Option<String>> {
        let parent_of: HashMap<&str, Option<&str>> =
            self.layers.iter().map(|l| (l.name.as_str(), l.parent_name.as_deref())).collect();
        let depends = |layer: &str| {
            let mut name = Some(layer);
            // At most one step per layer: a refinement cycle must not loop forever.
            for _ in 0..=self.layers.len() {
                let Some(current) = name else { return false };
                if changed.contains(current) {
                    return true;
                }
                name = parent_of.get(current).copied().flatten();
            }
            false
        };
        self.layers.iter().filter(|l| depends(&l.name)).map(|l| Some(l.name.clone())).collect()
    }
}

/// Names of the layers added, removed or rendered differently.
fn changed_layers(before: &RenderedLayers, after: &RenderedLayers) -> HashSet<String> {
    let (old, new) = (before.source_by_name(), after.source_by_name());
    let mut changed: HashSet<String> = HashSet::new();
    for (name, source) in &new {
        if old.get(name) != Some(source) {
            changed.insert(name.to_string());
        }
    }
    changed.extend(old.keys().filter(|name| !new.contains_key(*name)).map(|name| name.to_string()));
    changed
}

/// Resolves the `views` of `source` (all views when it declares no layers).
fn check_views(source: &str, rendered: &RenderedLayers, views: &[Option<String>]) -> Result<(), String> {
    let parsed = db::parse_source("db.bspec", source)?;
    if rendered.layers.is_empty() {
        return db::check_layer_views("db.bspec", || Ok(parsed.clone()), ViewCheck::Structure);
    }
    db::check_views("db.bspec", &parsed, views, ViewCheck::Structure)
}

/// An error if the write from `before` to `after` breaks a view it affects that was fine
/// before the write.
pub fn check_write(before: &RenderedLayers, after: &RenderedLayers) -> Result<(), String> {
    let changed = changed_layers(before, after);
    if changed.is_empty() {
        return Ok(());
    }
    let Err(error) = check_views(&after.source(), after, &after.views_depending_on(&changed)) else {
        return Ok(());
    };
    if check_views(&before.source(), before, &before.views_depending_on(&changed)).is_ok() {
        return Err(format!("change rejected: the spec would no longer parse or resolve: {}", error));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rendered(layers: &[(&str, Option<&str>, &str)]) -> RenderedLayers {
        RenderedLayers {
            layers: layers
                .iter()
                .enumerate()
                .map(|(i, (name, parent, _))| LayerRow {
                    id: i as i64 + 1,
                    name: name.to_string(),
                    parent_name: parent.map(str::to_string),
                    subsystem: "S".to_string(),
                    _sort_order: i as i64,
                })
                .collect(),
            sources: layers
                .iter()
                .map(|(name, parent, body)| match parent {
                    Some(p) => format!("layer {} refines {}\n{}\n", name, p, body),
                    None => format!("layer {}\n{}\n", name, body),
                })
                .collect(),
        }
    }

    /// Only the changed layer and its descendants are affected; a deleted layer's children
    /// are affected through their dangling parent name.
    #[test]
    fn a_write_affects_the_changed_layers_and_their_descendants() {
        let before = rendered(&[("a", None, ""), ("b", Some("a"), ""), ("c", Some("b"), ""), ("x", Some("a"), "")]);
        let after = rendered(&[("a", None, ""), ("b", Some("a"), "rule R { true }"), ("c", Some("b"), ""), ("x", Some("a"), "")]);
        let changed = changed_layers(&before, &after);
        assert_eq!(changed, HashSet::from(["b".to_string()]));
        assert_eq!(after.views_depending_on(&changed), [Some("b".to_string()), Some("c".to_string())]);

        let deleted = rendered(&[("a", None, ""), ("c", Some("b"), ""), ("x", Some("a"), "")]);
        let changed = changed_layers(&before, &deleted);
        assert_eq!(deleted.views_depending_on(&changed), [Some("c".to_string())]);
        assert!(check_write(&before, &deleted).is_err(), "deleting a refined layer must be refused");
        assert!(check_write(&before, &after).is_ok());
    }
}
