//! The structure check of writes: an edit through the API is rolled back if it leaves a
//! layer view unparsable or unresolvable (e.g. a layer refining itself, or a `map` on a base
//! resource). Such a write would break verification of every layer, not just report a
//! finding. A view that was already broken stays editable so it can be repaired.
//!
//! On a large spec (64 layers, 800 KB) re-rendering the spec twice and resolving all 64 views
//! for every write held the DB thread for seconds. So:
//! - the spec is rendered once per write (the "before" rendering is the state snapshot reads
//!   already made);
//! - only the views a write can affect are resolved: those of the layers whose rendering
//!   changed, and of their descendants;
//! - each of those views resolves only its own chain's refinements, and they are resolved in
//!   parallel (`db::failing_structure_views`): a write to the base layer of 64 layers × 300
//!   refined actions affects all 64, which took 0.15 s each;
//! - the spec before the write is resolved again only for views that fail after it and are
//!   not known to have resolved before (`RenderedLayers::resolving_views`), so a refused
//!   write costs no more than an accepted one.

use std::collections::{HashMap, HashSet};
use std::sync::{Mutex, PoisonError};

use crate::db::{self, Db, LayerRow, ViewCheck};

/// Every layer's row and rendered source, in rendering order.
pub struct RenderedLayers {
    pub layers: Vec<LayerRow>,
    pub sources: Vec<String>,
    /// Layers whose views are known to resolve in this spec: they resolved when a write
    /// produced it, or when an earlier write did and nothing that affects them changed since,
    /// or a refused write resolved them here. Empty for a spec just read from the DB. In a
    /// mutex because refused writes add to it while the spec is shared as the state snapshot.
    resolving_views: Mutex<HashSet<String>>,
}

impl RenderedLayers {
    pub fn read(db: &Db) -> Result<Self, String> {
        let layers = db.load_layers()?;
        let sources = layers.iter().map(|l| db.render_layer_bspec(l)).collect::<Result<Vec<_>, _>>()?;
        Ok(RenderedLayers { layers, sources, resolving_views: Mutex::default() })
    }

    fn known_resolving_views(&self) -> HashSet<String> {
        self.resolving_views.lock().unwrap_or_else(PoisonError::into_inner).clone()
    }

    fn set_resolving_views(&mut self, views: HashSet<String>) {
        *self.resolving_views.get_mut().unwrap_or_else(PoisonError::into_inner) = views;
    }

    fn learn_resolving_views(&self, views: impl IntoIterator<Item = String>) {
        self.resolving_views.lock().unwrap_or_else(PoisonError::into_inner).extend(views);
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
    fn views_depending_on(&self, changed: &HashSet<String>) -> Vec<String> {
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
        self.layers.iter().filter(|l| depends(&l.name)).map(|l| l.name.clone()).collect()
    }

    fn has_layer(&self, name: &str) -> bool {
        self.layers.iter().any(|l| l.name == name)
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

/// The `views` of `source` that do not resolve, with their errors. If the source does not
/// even parse, every view fails with the parse error.
fn failing_views(source: &str, views: &[String]) -> HashMap<String, String> {
    match db::parse_source("db.bspec", source) {
        Ok(parsed) => db::failing_structure_views("db.bspec", &parsed, views).into_iter().collect(),
        Err(error) => views.iter().map(|view| (view.clone(), error.clone())).collect(),
    }
}

fn rejected(error: &str) -> String {
    format!("change rejected: the spec would no longer parse or resolve: {}", error)
}

/// An error if the write from `before` to `after` breaks a view it affects that resolved
/// before the write (a view that was already broken stays editable, so it can be
/// repaired). Records which views are known to resolve: in `after` on success, and in
/// `before` for those it had to resolve there (the spec stays `before` when refused).
pub fn check_write(before: &RenderedLayers, after: &mut RenderedLayers) -> Result<(), String> {
    let changed = changed_layers(before, after);
    let known_before = before.known_resolving_views();
    if changed.is_empty() {
        after.set_resolving_views(known_before);
        return Ok(());
    }
    if after.layers.is_empty() {
        // Every layer was deleted: an empty spec, checked as its single (implicit) view.
        return db::check_layer_views("db.bspec", || db::parse_source("db.bspec", &after.source()), ViewCheck::Structure)
            .map_err(|error| rejected(&error));
    }
    let affected = after.views_depending_on(&changed);
    let failing_after = failing_views(&after.source(), &affected);

    // A failing view is refused if it resolved before. That is known for views in
    // `resolving_views`, and for a new layer's (it had no view to be broken); the rest
    // are resolved in the spec as it was before.
    let unknown_before: Vec<String> = failing_after
        .keys()
        .filter(|view| !known_before.contains(*view) && before.has_layer(view))
        .cloned()
        .collect();
    let failing_before = if unknown_before.is_empty() { HashMap::new() } else { failing_views(&before.source(), &unknown_before) };
    before.learn_resolving_views(unknown_before.into_iter().filter(|view| !failing_before.contains_key(view)));
    let newly_broken = affected
        .iter()
        .filter(|view| failing_after.contains_key(*view) && !failing_before.contains_key(*view))
        .find_map(|view| failing_after.get(view));
    if let Some(error) = newly_broken {
        return Err(rejected(error));
    }

    let known_after = if failing_after.is_empty() {
        // Views the write does not affect resolve as before: their resolution reads only
        // their own chain, which is unchanged, and the `layer` lines, whose changes the
        // affected views checked.
        let unaffected_known = known_before.into_iter().filter(|view| after.has_layer(view) && !changed.contains(view));
        unaffected_known.chain(affected).collect()
    } else {
        // Some affected view was already broken and still is (e.g. a refinement cycle);
        // that may break other views too, so only the affected views that resolved are known.
        affected.into_iter().filter(|view| !failing_after.contains_key(view)).collect()
    };
    after.set_resolving_views(known_after);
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
            resolving_views: Mutex::default(),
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
        assert_eq!(after.views_depending_on(&changed), ["b", "c"]);

        let mut deleted = rendered(&[("a", None, ""), ("c", Some("b"), ""), ("x", Some("a"), "")]);
        let changed = changed_layers(&before, &deleted);
        assert_eq!(deleted.views_depending_on(&changed), ["c"]);
        assert!(check_write(&before, &mut deleted).is_err(), "deleting a refined layer must be refused");
        let mut after = after;
        assert!(check_write(&before, &mut after).is_ok());
    }

    fn views(names: &[&str]) -> HashSet<String> {
        names.iter().map(|n| n.to_string()).collect()
    }

    /// Accepted writes record which views resolve, so a write that breaks one of them is
    /// refused without resolving the spec before it again. Views not known to resolve are
    /// resolved before the write; one that was already broken stays editable.
    #[test]
    fn known_resolving_views_decide_without_resolving_the_spec_before() {
        let start = rendered(&[("a", None, ""), ("b", Some("a"), "")]);
        let mut edited = rendered(&[("a", None, "rule R { true }"), ("b", Some("a"), "")]);
        check_write(&start, &mut edited).unwrap();
        assert_eq!(edited.known_resolving_views(), views(&["a", "b"]));

        // The "before" spec is marked as resolving everywhere but rendered unparsable: had
        // it been resolved again, the break would count as already there and be accepted.
        let mut known_good_but_garbled = rendered(&[("a", None, "rule R { true }"), ("b", Some("a"), "")]);
        known_good_but_garbled.sources[0].push_str("}}} garbage");
        known_good_but_garbled.set_resolving_views(views(&["a", "b"]));
        let mut broken = rendered(&[("a", None, "rule R { true }"), ("b", Some("b"), "")]);
        assert!(check_write(&known_good_but_garbled, &mut broken).is_err());

        // Not known: resolved again, found broken before too, so the write is accepted, and
        // only what the write checked is known afterwards.
        known_good_but_garbled.set_resolving_views(HashSet::new());
        let mut still_broken = rendered(&[("a", None, "rule R { true } }}}"), ("b", Some("a"), "")]);
        assert!(check_write(&known_good_but_garbled, &mut still_broken).is_ok());
        assert!(still_broken.known_resolving_views().is_empty());

        // A refused write leaves the spec as it was, now known to resolve where it checked.
        let start = rendered(&[("a", None, ""), ("b", Some("a"), "")]);
        let mut cycle = rendered(&[("a", None, ""), ("b", Some("b"), "")]);
        assert!(check_write(&start, &mut cycle).is_err());
        assert_eq!(start.known_resolving_views(), views(&["b"]));
    }
}
