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
//! - the order of `delegate` blocks within a layer, which the DB groups by target layer;
//! - the `system` line before a qualified action or event (`S.H`): its owner is the system
//!   its qualifier names, so the DB stores that and renders no `system` line for it.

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
    push_all("action", debug_all(&without_owner_lines_of_qualified(&spec.actions, |a| (&a.name, &mut a.system_idx))));
    push_all("refine action", debug_all(&spec.refine_actions));
    push_all("event", debug_all(&without_owner_lines_of_qualified(&spec.events, |e| (&e.name, &mut e.system_idx))));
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

/// `decls` with the parser's owner (the `system` line before it) cleared for every qualified
/// name: layer resolution takes the owner of `S.H` from its qualifier alone.
fn without_owner_lines_of_qualified<T: Clone>(decls: &[T], name_and_owner: impl Fn(&mut T) -> (&String, &mut Option<usize>)) -> Vec<T> {
    let mut decls = decls.to_vec();
    for decl in &mut decls {
        let (name, owner) = name_and_owner(decl);
        if name.contains('.') {
            *owner = None;
        }
    }
    decls
}

fn debug_all<T: std::fmt::Debug>(items: &[T]) -> Vec<String> {
    items.iter().map(|item| without_locations(&format!("{:?}", item))).collect()
}

/// `text` (a derived `Debug` rendering) with every `SrcLoc { .. }` value replaced by `SrcLoc`.
///
/// This works on the structure of `Debug` output rather than on raw text: user text only
/// ever appears in it as quoted, escaped string literals (the AST has no `char` fields or
/// custom `Debug` impls), so `SrcLoc {` outside a literal is always a location, and one
/// inside a literal (a lock name, a subcode) is kept as it is. A location holds only numbers,
/// so the first `}` after it closes it.
fn without_locations(text: &str) -> String {
    const MARKER: &str = "SrcLoc {";
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if c == '"' {
            let literal_len = string_literal_len(rest);
            out.push_str(&rest[..literal_len]);
            rest = &rest[literal_len..];
        } else if rest.starts_with(MARKER) {
            out.push_str("SrcLoc");
            let fields = &rest[MARKER.len()..];
            rest = fields.find('}').map_or("", |end| &fields[end + 1..]);
        } else {
            out.push(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    out
}

/// Length in bytes of the `Debug` string literal that `text` starts with (quotes included);
/// all of `text` if it is unterminated.
fn string_literal_len(text: &str) -> usize {
    let mut escaped = false;
    for (offset, c) in text.char_indices().skip(1) {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '"' => return offset + 1,
            _ => {}
        }
    }
    text.len()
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

    /// Text that looks like a location inside a string literal is not a location: it used to
    /// hide the rest of the declaration up to the next `}` from the comparison.
    #[test]
    fn location_lookalikes_in_string_literals_hide_nothing() {
        let spec = |timeout: u32| {
            let source = format!(
                "resource R {{ states {{ A }} }}\naction F(r: R) serialized(\"SrcLoc {{ x\") timeout {}ms {{ on Ok }}\n",
                timeout
            );
            parse_source("t.bspec", &source).unwrap()
        };
        assert_eq!(first_difference(&spec(5), &spec(5)), None);
        let difference = first_difference(&spec(5), &spec(6)).expect("the timeouts differ");
        assert!(difference.contains("timeout_ms: Some(6)"), "{}", difference);
    }
}
