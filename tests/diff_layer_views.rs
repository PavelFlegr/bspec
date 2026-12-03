//! `bspec-rs diff` across layered and unlayered specs: `--layer`, and every leaf view of the
//! new spec when the old one has no layers.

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
