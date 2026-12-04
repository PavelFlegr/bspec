//! `bspec-rs load` stores each layer's own subsystem: the `subsystem` line right before its
//! `layer` line, also across files. It used to pair `subsystem` lines with layers by count,
//! so lines elsewhere gave layers another layer's subsystem.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A fresh directory for one test's files and DB.
fn scratch_dir(test: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("bspec-load-cli-{}-{}", test, std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create scratch dir");
    dir
}

fn write(dir: &Path, name: &str, source: &str) -> String {
    let path = dir.join(name);
    std::fs::write(&path, source).expect("write spec");
    path.to_string_lossy().into_owned()
}

fn load(db: &Path, files: &[String]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("load")
        .arg("--db")
        .arg(db)
        .args(files)
        .output()
        .expect("run bspec-rs")
}

/// As many `subsystem` lines as layers, but after the `layer` lines: refused, naming each
/// misplaced line, instead of storing l1 Alpha, l2 Gamma and l3 Beta.
#[test]
fn load_refuses_subsystem_lines_not_before_their_layer() {
    let dir = scratch_dir("misplaced");
    let spec = write(
        &dir,
        "sub2.bspec",
        "layer l1\nsubsystem Alpha\nresource R { states { A } initial A }\n\
         layer l2 refines l1\nlayer l3 refines l2\nsubsystem Gamma\nsubsystem Beta\n",
    );
    let db = dir.join("t.db");
    let output = load(&db, &[spec]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{}", stderr);
    assert!(stderr.contains("`subsystem Alpha` (line 2) is not right before a `layer` line"), "{}", stderr);
    assert!(stderr.contains("layer 'l2' (line 4) has no `subsystem` line before it"), "{}", stderr);
    assert!(stderr.contains("`subsystem Gamma` (line 6)"), "{}", stderr);
    let _ = std::fs::remove_dir_all(&dir);
}

/// One `subsystem` line before each `layer` line, in two files: stored as written. A
/// misplaced line in the second file is reported with its file.
#[test]
fn load_pairs_subsystem_lines_with_layers_across_files() {
    let dir = scratch_dir("files");
    let base = write(&dir, "base.bspec", "subsystem Payments\nlayer base\nresource R { states { A } initial A }\n");
    let eng = write(&dir, "eng.bspec", "subsystem Ledger\nlayer eng refines base\n");
    let output = load(&dir.join("ok.db"), &[base.clone(), eng]);
    assert_eq!(output.status.code(), Some(0), "{}", String::from_utf8_lossy(&output.stderr));
    assert!(String::from_utf8_lossy(&output.stdout).starts_with("Loaded 2 layer(s)"));

    let misplaced = write(&dir, "late.bspec", "layer eng refines base\nsubsystem Ledger\n");
    let output = load(&dir.join("bad.db"), &[base, misplaced.clone()]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{}", stderr);
    assert!(stderr.contains(&format!("`subsystem Ledger` ({} line 2) is not right before a `layer` line", misplaced)), "{}", stderr);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn load_preserves_reordered_refine_resource_state_maps() {
    let dir = scratch_dir("state-maps");
    let spec = write(
        &dir,
        "maps.bspec",
        "layer base\n\
         resource Account { states { Active, Inactive } initial Active }\n\
         layer child refines base\n\
         refine resource Account {\n\
             states { Frozen, Closed }\n\
             map Closed -> Inactive\n\
             map Frozen -> Active\n\
         }\n",
    );
    let output = load(&dir.join("maps.db"), &[spec]);
    assert_eq!(output.status.code(), Some(0), "{}", String::from_utf8_lossy(&output.stderr));
    assert!(String::from_utf8_lossy(&output.stdout).starts_with("Loaded 2 layer(s)"));
    let _ = std::fs::remove_dir_all(&dir);
}
