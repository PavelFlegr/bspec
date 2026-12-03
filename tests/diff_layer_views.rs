//! `bspec-rs diff` across layered and unlayered specs: `--layer`, every leaf view of the
//! unlayered side's counterpart, new leaf layers, and which equal changes are merged.

use std::path::PathBuf;
use std::process::Command;

const UNLAYERED: &str = "resource A { states { X } v: int }\n\
    action F(a: A) { on NotFound on ResourceUnavailable on Timeout on Ok }\n";

/// Two leaves; `F` survives only in leaf `l1`.
const TWO_LEAVES: &str = "layer base\n\
    resource A { states { X } v: int }\n\
    layer l1 refines base\n\
    action F(a: A) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
    layer l2 refines base\n";

fn diff(case: &str, args: &[&str], old_src: &str, new_src: &str) -> (Option<i32>, String, String) {
    let dir = std::env::temp_dir().join(format!("bspec-diff-views-{}-{}", std::process::id(), case));
    std::fs::create_dir_all(&dir).unwrap();
    let old_path: PathBuf = dir.join("old.bspec");
    let new_path: PathBuf = dir.join("new.bspec");
    std::fs::write(&old_path, old_src).unwrap();
    std::fs::write(&new_path, new_src).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("diff")
        .args(args)
        .arg(&old_path)
        .arg(&new_path)
        .output()
        .expect("failed to run bspec-rs");
    let _ = std::fs::remove_dir_all(&dir);
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// Used to fail with "choose one with --layer", which `diff` did not accept.
#[test]
fn unlayered_old_is_diffed_against_every_leaf_view() {
    let (code, stdout, stderr) = diff("all-leaves", &[], UNLAYERED, TWO_LEAVES);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[BREAKING_REMOVED_ACTION] (F)"), "{stdout}");
}

#[test]
fn layer_flag_selects_one_view() {
    let (code, stdout, stderr) = diff("layer-l1", &["--layer", "l1"], UNLAYERED, TWO_LEAVES);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    let (code, stdout, stderr) = diff("layer-l2", &["--layer", "l2"], UNLAYERED, TWO_LEAVES);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[BREAKING_REMOVED_ACTION] (F)"), "{stdout}");
}

#[test]
fn unknown_layer_is_an_error() {
    let (code, stdout, stderr) = diff("layer-unknown", &["--layer", "nope"], UNLAYERED, TWO_LEAVES);
    assert_eq!(code, Some(2), "{stdout}{stderr}");
    assert!(stderr.contains("unknown layer 'nope'"), "{stderr}");
}

/// `--layer` naming a layer neither (unlayered) spec has used to compare the whole specs and
/// exit 0, unlike `check --layer`.
#[test]
fn unknown_layer_with_two_unlayered_specs_is_an_error() {
    let (code, stdout, stderr) = diff("layer-unknown-unlayered", &["--layer", "zzz"], UNLAYERED, UNLAYERED);
    assert_eq!(code, Some(2), "{stdout}{stderr}");
    assert!(stderr.contains("unknown layer 'zzz'"), "{stderr}");
}

/// From a layered old spec to an unlayered new one only the removed layers were listed; the
/// removed resource `B` went unreported.
#[test]
fn layered_old_is_diffed_against_an_unlayered_new_spec() {
    let old = "layer base\n\
        resource A { states { X } v: int }\n\
        layer eng refines base\n\
        resource B { states { X } }\n";
    let new = "resource A { states { X } v: int }\n";
    let (code, stdout, stderr) = diff("layered-to-unlayered", &[], old, new);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[BREAKING_REMOVED_RESOURCE] (B)"), "{stdout}");
    assert!(stdout.contains("[BREAKING_REMOVED_LAYER] (eng)"), "{stdout}");
}

/// Each leaf declared its own `T`; removing both is two changes, which used to be merged into
/// one because the messages are equal. A change of a shared ancestor is still listed once.
#[test]
fn equal_changes_of_different_declarations_are_listed_per_view() {
    let old = "layer base\n\
        resource A { states { X } v: int }\n\
        resource S { states { X } }\n\
        layer l1 refines base\n\
        resource T { states { X } }\n\
        layer l2 refines base\n\
        resource T { states { Y } }\n";
    let new = "layer base\n\
        resource A { states { X } v: int }\n\
        layer l1 refines base\n\
        layer l2 refines base\n";
    let (code, stdout, stderr) = diff("same-text-two-decls", &[], old, new);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert_eq!(stdout.matches("[BREAKING_REMOVED_RESOURCE] (T)").count(), 2, "{stdout}");
    assert!(stdout.contains("[layer l1]") && stdout.contains("[layer l2]"), "{stdout}");
    assert_eq!(stdout.matches("[BREAKING_REMOVED_RESOURCE] (S)").count(), 1, "{stdout}");
}

/// A new leaf layer under an existing one (with a new rule) was never compared when the old
/// spec is layered: only old layers were paired.
#[test]
fn new_leaf_layer_is_diffed_against_its_nearest_old_ancestor() {
    let old = "layer product\n\
        resource Account { states { Active, Frozen } initial Active balance : int }\n\
        layer engineering refines product\n";
    let new = format!("{old}layer ops refines engineering\nrule R_POS {{ forall a: Account => a.balance >= 0 }}\n");
    let (code, stdout, stderr) = diff("new-leaf", &[], old, &new);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[BREAKING_ADDED_RULE] (R_POS)"), "{stdout}");
}

/// Each leaf tightens its own permission on the shared action `F`: two edits, so two changes.
/// They used to be merged into one untagged line because the action (the subject) is shared.
#[test]
fn permission_changes_of_different_leaves_are_listed_per_view() {
    let spec = |l1_body: &str, l2_body: &str| {
        format!(
            "layer base\n\
             group Customer\n\
             resource R {{ states {{ A }} initial A }}\n\
             action F(r: R) {{ on Unauthorized on NotFound on ResourceUnavailable on Timeout on Ok }}\n\
             layer l1 refines base\n\
             permission P1 on F(actor, r) {{ {l1_body} }}\n\
             layer l2 refines base\n\
             permission P2 on F(actor, r) {{ {l2_body} }}\n"
        )
    };
    let old = spec("true", "true");
    let (code, stdout, stderr) = diff("perm-per-leaf", &[], &old, &spec("actor in Customer", "actor in Customer"));
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert_eq!(stdout.matches("[BREAKING_TIGHTENED_PERMISSION] (F)").count(), 2, "{stdout}");
    assert!(stdout.contains("[layer l1]") && stdout.contains("[layer l2]"), "{stdout}");
    // Only l1's permission tightened: one change.
    let (code, stdout, stderr) = diff("perm-one-leaf", &[], &old, &spec("actor in Customer", "true"));
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert_eq!(stdout.matches("[BREAKING_TIGHTENED_PERMISSION] (F)").count(), 1, "{stdout}");
}

/// Each leaf adds its own `system Vendor in InternalSystem` line: two edits, so two changes.
/// They used to be merged because the system (the subject) is declared in the shared base.
#[test]
fn system_line_changes_of_different_leaves_are_listed_per_view() {
    let base = "layer base\n\
        group InternalSystem\n\
        system Vendor\n\
        resource R { states { A } initial A }\n";
    let old = format!("{base}layer l1 refines base\nlayer l2 refines base\n");
    let new = format!(
        "{base}layer l1 refines base\nsystem Vendor in InternalSystem\nlayer l2 refines base\nsystem Vendor in InternalSystem\n"
    );
    let (code, stdout, stderr) = diff("system-line-per-leaf", &[], &old, &new);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert_eq!(stdout.matches("[BREAKING_WEAKENED_PII_EGRESS] (Vendor)").count(), 2, "{stdout}");
    assert!(stdout.contains("[layer l1]") && stdout.contains("[layer l2]"), "{stdout}");
}

/// An explicit `layer default` (no parent, the only layer) composes like the implicit one, so
/// dropping that redundant line used to report `BREAKING_REMOVED_LAYER (default)`.
#[test]
fn dropping_an_explicit_default_layer_line_removes_no_layer() {
    let explicit = format!("layer default\n{UNLAYERED}");
    let (code, stdout, stderr) = diff("drop-default-line", &[], &explicit, UNLAYERED);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    let (code, stdout, stderr) = diff("add-default-line", &[], UNLAYERED, &explicit);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    // A change is still found through the explicit line.
    let (code, stdout, stderr) = diff("drop-default-and-action", &[], &explicit, "resource A { states { X } v: int }\n");
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[BREAKING_REMOVED_ACTION] (F)") && !stdout.contains("REMOVED_LAYER"), "{stdout}");
}

const THREE_LAYERS: &str = "layer base\n\
    resource A { states { X } }\n\
    layer l1 refines base\n\
    layer l2 refines base\n\
    action F(a: A) { on NotFound on ResourceUnavailable on Timeout on Ok }\n";

const TWO_LAYERS: &str = "layer base\n\
    resource A { states { X } }\n\
    layer l1 refines base\n";

/// `--layer l2` where only the old spec declares `l2` used to exit 2 ("unknown layer"); the
/// layer was removed.
#[test]
fn layer_flag_naming_a_removed_layer_reports_its_removal() {
    let (code, stdout, stderr) = diff("layer-removed", &["--layer", "l2"], THREE_LAYERS, TWO_LAYERS);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[BREAKING_REMOVED_LAYER] (l2)"), "{stdout}");
}

/// `--layer` naming a layer only the new spec declares compares it against the old view of its
/// nearest ancestor (it used to exit 2).
#[test]
fn layer_flag_naming_a_new_layer_diffs_it_against_its_old_ancestor() {
    let (code, stdout, stderr) = diff("layer-added", &["--layer", "l2"], TWO_LAYERS, THREE_LAYERS);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    // What the new layer adds is checked: a rule existing `Y` rows may violate.
    let old = "layer base\nresource A { states { X, Y } }\nlayer l1 refines base\n";
    let new = format!("{old}layer l2 refines base\nrule R {{ forall a: A => a.state == X }}\n");
    let (code, stdout, stderr) = diff("layer-added-rule", &["--layer", "l2"], old, &new);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[BREAKING_ADDED_RULE] (R)"), "{stdout}");
}

const DEFAULT_AND_LEAF: &str = "layer default\n\
    resource A { states { X } v: int }\n\
    layer leaf refines default\n\
    resource Card { k: int }\n";

/// A spec whose only layer is an explicit parentless `layer default` is an unlayered spec in
/// every mode: dropping all layer lines (or all but `layer default`) removes only `leaf`, and
/// `--layer leaf` reports `leaf` removed and compares the leaf view against the whole new
/// spec either way, like `diff` without `--layer`. With the explicit line, `default` used to be
/// reported removed; `--layer leaf` used to report `leaf` removed only with the line, and
/// without it (exit 0 for a leaf without other changes) only compared.
#[test]
fn explicit_lone_default_layer_is_unlayered_in_every_mode() {
    let lone_default = format!("layer default\n{UNLAYERED}");
    let plain_new = "resource A { states { X } v: int }\n";
    let lone_default_new = format!("layer default\n{plain_new}");
    for (case, new) in [("plain", plain_new), ("lone-default", lone_default_new.as_str())] {
        let (code, stdout, stderr) = diff(&format!("lone-default-whole-{case}"), &[], DEFAULT_AND_LEAF, new);
        assert_eq!(code, Some(1), "{stdout}{stderr}");
        assert!(stdout.contains("[BREAKING_REMOVED_LAYER] (leaf)"), "{stdout}");
        assert!(stdout.contains("[BREAKING_REMOVED_RESOURCE] (Card)"), "{stdout}");
        assert!(!stdout.contains("(default)"), "{stdout}");
        let (code, stdout, stderr) = diff(&format!("lone-default-leaf-{case}"), &["--layer", "leaf"], DEFAULT_AND_LEAF, new);
        assert_eq!(code, Some(1), "{stdout}{stderr}");
        assert!(stdout.contains("[BREAKING_REMOVED_RESOURCE] (Card)"), "{stdout}");
        assert!(stdout.contains("[BREAKING_REMOVED_LAYER] (leaf)") && !stdout.contains("(default)"), "{stdout}");
    }
    // `--layer default` from an unlayered spec (with or without the line) to a layered one
    // compares it against the new leaf view, like `diff` without `--layer`; it used to report
    // `default` removed (with the line) or exit 2 (without).
    let layered = "layer x\nresource A { states { X } v: int }\naction F(a: A) { on NotFound on ResourceUnavailable on Timeout on Ok }\n";
    for (case, old) in [("plain", UNLAYERED), ("lone-default", lone_default.as_str())] {
        let (code, stdout, stderr) = diff(&format!("lone-default-flag-{case}"), &["--layer", "default"], old, layered);
        assert_eq!(code, Some(0), "{stdout}{stderr}");
    }
}

/// `--layer leaf` from a spec whose leaf adds nothing breaking to an unlayered new spec: the
/// leaf layer is gone, as `diff` without `--layer` says. It used to exit 0.
#[test]
fn layer_flag_naming_a_layer_an_unlayered_new_spec_dropped_reports_it_removed() {
    let old = "layer default\nresource A { states { On } x: int }\nlayer leaf refines default\nrule R { forall a: A => a.x >= 0 }\n";
    let new = "resource A { states { On } x: int }\n";
    let (code, stdout, stderr) = diff("dropped-leaf-flag", &["--layer", "leaf"], old, new);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[BREAKING_REMOVED_LAYER] (leaf)"), "{stdout}");
}

/// `--layer default` from an unlayered spec to one whose root layer is named `default` (with a
/// leaf below it) compares against every new leaf view, as when the root has another name. It
/// used to compare only the new `default` view and miss the leaf's new rule.
#[test]
fn layer_default_from_unlayered_compares_every_leaf_whatever_the_root_is_named() {
    let old = "resource A { states { On } x: int }\n";
    for root in ["default", "base"] {
        let new = format!("layer {root}\nresource A {{ states {{ On }} x: int }}\nlayer leaf refines {root}\nrule R {{ forall a: A => a.x >= 0 }}\n");
        let (code, stdout, stderr) = diff(&format!("default-flag-root-{root}"), &["--layer", "default"], old, &new);
        assert_eq!(code, Some(1), "{root}: {stdout}{stderr}");
        assert!(stdout.contains("[BREAKING_ADDED_RULE] (R)"), "{root}: {stdout}");
    }
}

/// `--layer default` from a layered old spec with several leaves to an unlayered new one used
/// to compare nothing and exit 0; like without `--layer`, the new spec is compared against
/// every old leaf view (the action `F` only leaf `l1` had is gone).
#[test]
fn layer_default_to_unlayered_compares_every_old_leaf() {
    let new = "resource A { states { X } v: int }\n";
    let (code, stdout, stderr) = diff("layer-default-to-unlayered", &["--layer", "default"], TWO_LEAVES, new);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[BREAKING_REMOVED_ACTION] (F)"), "{stdout}");
    assert!(!stdout.contains("BREAKING_REMOVED_LAYER"), "only the default layer is compared: {stdout}");
}
