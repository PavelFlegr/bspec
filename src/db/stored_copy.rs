//! Does the copy of a spec that the DB stores and renders back say exactly what the imported
//! spec said?
//!
//! Passing sema is not enough: a renderer that trims a lock name (`"k "` becomes `"k"`) or
//! drops an empty one still produces a valid spec, just a different one, and the user would
//! never learn that the stored spec is not the one they imported. So `import_checked` parses
//! the rendered copy and compares its syntax tree with the import's, declaration by
//! declaration, ignoring only what storing legitimately changes:
//! - source locations (the rendering has its own layout);
//! - the file list, `subsystem` lines and imports, which the DB does not store per declaration;
//! - the implicit `default` layer, which the DB stores as an explicit layer of that name;
//! - the order of `delegate` blocks within a layer, which the DB groups by target layer.

use crate::ast::{LayerDecl, Spec, SrcLoc};

/// The first declaration of `stored` that differs from `original`, described for an error
/// message; `None` if both say the same.
pub fn first_difference(original: &Spec, stored: &Spec) -> Option<String> {
    let (original, stored) = (declarations(original), declarations(stored));
    for (index, (before, after)) in original.iter().zip(&stored).enumerate() {
        if before != after {
            return Some(format!("declaration {} differs:\n  imported: {}\n  stored:   {}", index + 1, before, after));
        }
    }
    if original.len() != stored.len() {
        return Some(format!("the import has {} declarations, the stored copy {}", original.len(), stored.len()));
    }
    None
}

/// Every declaration of `spec` as location-free text, in a canonical order.
fn declarations(spec: &Spec) -> Vec<String> {
    let mut out = Vec::new();
    let mut layers = spec.layers.clone();
    if layers.is_empty() {
        // A spec without declarations has no layer; the DB still stores one named `default`.
        layers.push(LayerDecl {
            name: "default".to_string(),
            parent_name: None,
            parent_idx: None,
            loc: SrcLoc { line: 0, col: 0, file: 0 },
            is_implicit: true,
        });
    }
    for layer in &mut layers {
        layer.is_implicit = false;
    }
    let mut push_all = |kind: &str, items: Vec<String>| out.extend(items.into_iter().map(|item| format!("{kind} {item}")));
    push_all("layer", debug_all(&layers));
    push_all("system", debug_all(&spec.systems));
    push_all("group", debug_all(&spec.groups));
    push_all("resource", debug_all(&spec.resources));
    push_all("refine resource", debug_all(&spec.refine_resources));
    push_all("relation", debug_all(&spec.relations));
    push_all("rule", debug_all(&spec.rules));
    push_all("liveness", debug_all(&spec.liveness));
    push_all("permission", debug_all(&spec.permissions));
    push_all("action", debug_all(&spec.actions));
    push_all("refine action", debug_all(&spec.refine_actions));
    push_all("event", debug_all(&spec.events));
    // Delegation items one by one, grouped as the DB renders them: per layer, by target.
    let mut delegations: Vec<_> = spec
        .delegates
        .iter()
        .flat_map(|d| d.items.iter().map(move |item| (d.from_layer, d.target_layer_name.clone(), without_locations(&format!("{:?}", item)))))
        .collect();
    delegations.sort_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
    push_all(
        "delegation",
        delegations.into_iter().map(|(from, target, item)| format!("from layer {from} to {target}: {item}")).collect(),
    );
    out
}

fn debug_all<T: std::fmt::Debug>(items: &[T]) -> Vec<String> {
    items.iter().map(|item| without_locations(&format!("{:?}", item))).collect()
}

/// `text` (a `Debug` rendering) with every `SrcLoc { .. }` replaced by `SrcLoc`.
fn without_locations(text: &str) -> String {
    const MARKER: &str = "SrcLoc {";
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find(MARKER) {
        out.push_str(&rest[..start]);
        out.push_str("SrcLoc");
        let after_marker = &rest[start + MARKER.len()..];
        // A location holds only numbers, so its first `}` closes it.
        rest = after_marker.find('}').map_or("", |end| &after_marker[end + 1..]);
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db::parse_source;

    #[test]
    fn layout_and_locations_do_not_matter_but_names_do() {
        let spec = |src: &str| parse_source("t.bspec", src).unwrap();
        let a = spec("resource R { states { A } }\naction F(r: R) serialized(\"k\") { on Ok }\n");
        let b = spec("\n\nresource R {\n  states { A }\n}\n\naction F(r: R) serialized(\"k\") {\n on Ok\n}\n");
        assert_eq!(first_difference(&a, &b), None);
        let c = spec("resource R { states { A } }\naction F(r: R) serialized(\"k \") { on Ok }\n");
        assert!(first_difference(&a, &c).is_some_and(|d| d.contains("\"k \"")));
    }
}
