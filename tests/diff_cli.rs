//! Regression tests for `bspec-rs diff`: each case writes an old/new spec pair to a temp
//! directory and checks the reported breaking-change kinds and exit code.

use std::path::PathBuf;
use std::process::Command;

struct DiffRun {
    exit_code: Option<i32>,
    stdout: String,
    stderr: String,
}

fn run_diff(case: &str, old_src: &str, new_src: &str) -> DiffRun {
    let dir = std::env::temp_dir().join(format!("bspec-diff-{}-{}", std::process::id(), case));
    std::fs::create_dir_all(&dir).unwrap();
    let old_path: PathBuf = dir.join("old.bspec");
    let new_path: PathBuf = dir.join("new.bspec");
    std::fs::write(&old_path, old_src).unwrap();
    std::fs::write(&new_path, new_src).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("diff")
        .arg(&old_path)
        .arg(&new_path)
        .output()
        .expect("failed to run bspec-rs");
    let _ = std::fs::remove_dir_all(&dir);
    DiffRun {
        exit_code: output.status.code(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn assert_breaking(run: &DiffRun, expected: &[&str]) {
    assert_eq!(run.exit_code, Some(1), "expected breaking changes\n{}{}", run.stdout, run.stderr);
    for line in expected {
        assert!(run.stdout.contains(line), "missing `{}` in:\n{}{}", line, run.stdout, run.stderr);
    }
}

#[test]
fn reordering_resources_is_not_breaking() {
    let old = "resource A { states { X } n : int }\n\
               resource B { states { Y } a : ref A }\n\
               action Get(b: B) -> B { on Ok }\n";
    let new = "resource B { states { Y } a : ref A }\n\
               resource A { states { X } n : int }\n\
               action Get(b: B) -> B { on Ok }\n";
    let run = run_diff("reorder", old, new);
    assert_eq!(run.exit_code, Some(0), "{}{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("no breaking changes"), "{}", run.stdout);
}

#[test]
fn contract_changes_are_breaking() {
    let old = "resource U { states { X } initial X  email : key  org : key  unique index(email) }\n\
               relation member(U, U)\n\
               action Do(a: int) timeout 100 serialized(\"lock_a\") { on Ok }\n\
               action Unbounded(a: int) { on Ok }\n\
               event E(u: U) { on X }\n\
               rule KeepMe { true }\n\
               permission P on Do(actor, a) { true }\n";
    let new = "resource U { states { X } initial X  email : key  org : key  unique index(email, org) }\n\
               action Do(a: int) timeout 5 ms serialized(\"lock_b\") { on Ok on NotFound }\n\
               action Unbounded(a: int) timeout 1 { on Ok }\n\
               event E(u: U, extra: int) { on X }\n";
    let run = run_diff("contract", old, new);
    assert_breaking(
        &run,
        &[
            "[BREAKING_DROPPED_INDEX] (U) unique index (email)",
            "[BREAKING_TIGHTENED_TIMEOUT] (Do)",
            "[BREAKING_TIGHTENED_TIMEOUT] (Unbounded)",
            "[BREAKING_WEAKENED_SERIALIZATION] (Do)",
            "[BREAKING_ADDED_ERROR_OUTCOME] (Do)",
            "[BREAKING_CHANGED_SIGNATURE] (E)",
            "[BREAKING_REMOVED_RULE] (KeepMe)",
            "[BREAKING_REMOVED_PERMISSION] (P)",
            "[BREAKING_REMOVED_RELATION] (member)",
        ],
    );
}

#[test]
fn changed_initial_state_is_breaking() {
    let run = run_diff(
        "initial",
        "resource R { states { A, B } initial A }\n",
        "resource R { states { A, B } initial B }\n",
    );
    assert_breaking(&run, &["[BREAKING_CHANGED_INITIAL_STATE] (R)"]);
}

#[test]
fn removal_in_sibling_leaf_layer_is_breaking() {
    let old = "layer product\nresource R { states { A } initial A }\n\
               layer mobile refines product\nresource M { states { A } initial A }\n\
               layer eng refines product\n";
    let new = "layer product\nresource R { states { A } initial A }\n\
               layer mobile refines product\n\
               layer eng refines product\n";
    let run = run_diff("sibling", old, new);
    assert_breaking(&run, &["[BREAKING_REMOVED_RESOURCE] (M)"]);
}

#[test]
fn removed_layer_is_breaking() {
    let old = "layer product\nresource R { states { A } initial A }\nlayer eng refines product\n";
    let new = "layer product\nresource R { states { A } initial A }\n";
    let run = run_diff("layer", old, new);
    assert_breaking(&run, &["[BREAKING_REMOVED_LAYER] (eng)"]);
}

/// Exit status contract: 0 = no breaking changes, 1 = breaking changes, 2 = could not diff.
#[test]
fn diff_errors_exit_2_not_1() {
    let unparsable = run_diff("parse-error", "resource R { states { A } initial A }\n", "resource R {\n");
    assert_eq!(unparsable.exit_code, Some(2), "{}{}", unparsable.stdout, unparsable.stderr);

    let missing = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args(["diff", "/nonexistent/old.bspec", "/nonexistent/new.bspec"])
        .output()
        .unwrap();
    assert_eq!(missing.status.code(), Some(2));
}

/// Runs `bspec-rs check <args> <spec>` on a temp file; returns (exit code, stdout).
fn run_check(case: &str, args: &[&str], src: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("bspec-check-{}-{}", std::process::id(), case));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("spec.bspec");
    std::fs::write(&path, src).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs")).arg("check").args(args).arg(&path).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Exit status contract: 0 = verified, 1 = findings, 2 = could not check.
#[test]
fn check_exit_codes_and_json_errors() {
    let (code, _) = run_check("ok", &[], "resource R { states { A } initial A }\n");
    assert_eq!(code, Some(0));
    let (code, _) = run_check("findings", &[], "resource R { states { A } initial A }\nrule Never { false }\n");
    assert_eq!(code, Some(1));

    let (code, stdout) = run_check("parse-json", &["--json"], "resource R {\n");
    assert_eq!(code, Some(2), "{}", stdout);
    assert!(stdout.trim_start().starts_with("{\"file\":"), "{}", stdout);
    assert!(stdout.contains("\"errors\":[\""), "{}", stdout);

    let (code, stdout) = run_check("sema-json", &["--json"], "resource R { states { A } initial Missing }\n");
    assert_eq!(code, Some(2), "{}", stdout);
    assert!(stdout.contains("\"errors\":[\""), "{}", stdout);
}
