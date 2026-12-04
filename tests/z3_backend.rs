//! `--solver z3`: the same findings as the built-in solver on a handful of specs whose checks
//! go through the solver. Skipped (passing) where z3 cannot be found; the solver-level
//! differential test is `smt::z3::tests`.

use std::process::{Command, Output};

/// Specs with solver-decided findings (dead branches, liveness, invariants, idempotency,
/// permissions, confused deputies) and the two extreme-constant cases.
const SPECS: &[&str] = &[
    "examples/layered/broken_advanced.bspec",
    "examples/layered/broken_verification.bspec",
    "examples/layered/broken_concurrency.bspec",
    "tests/specs/verify/reference_copy_bound_in_loop_body_liveness.bspec",
    "tests/specs/verify/return_outside_tx_before_later_tx.bspec",
    "tests/specs/verify/dead_permission_one_of_two.bspec",
    "tests/specs/verify/idempotency_cross_field.bspec",
    "tests/specs/smt/int_min_bound_sat.bspec",
    "tests/specs/frontend/int_literal_min.bspec",
    "tests/specs/verify/ref_rule_contradiction.bspec",
    "tests/specs/verify/extreme_int_comparisons_ok.bspec",
    "tests/specs/verify/pinned_int_overflow_multi_var_dead_branch.bspec",
    "tests/specs/verify/create_omitted_field_breaks_rule.bspec",
    "tests/specs/verify/idempotency_conditional_call_second_run.bspec",
];

fn check(solver: &str, spec: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["check", "--json", "--solver", solver, spec])
        .output()
        .expect("failed to run bspec-rs")
}

/// Kind, subject and location of each finding in a `check --json` report, sorted. The
/// message and counterexample are left out: the backends may find different models.
fn finding_keys(report: &str) -> Vec<String> {
    let mut keys: Vec<String> = report
        .lines()
        .filter_map(|line| {
            let start = line.find("{\"kind\":")?;
            let end = line.find(",\"message\":")?;
            Some(line[start..end].to_string())
        })
        .collect();
    keys.sort();
    keys
}

/// Whether `--solver z3` can run here (it exits 2 naming z3 when z3 is not found).
fn z3_available() -> bool {
    let probe = check("z3", SPECS[0]);
    let missing = probe.status.code() == Some(2) && String::from_utf8_lossy(&probe.stderr).contains("z3");
    if missing {
        eprintln!("z3 not found: skipping the z3 backend comparison");
    }
    !missing
}

#[test]
fn z3_finds_what_the_builtin_solver_finds() {
    if !z3_available() {
        return;
    }
    for spec in SPECS {
        let builtin = check("builtin", spec);
        let z3 = check("z3", spec);
        assert_eq!(builtin.status.code(), z3.status.code(), "{spec}: exit status differs");
        let (builtin, z3) = (String::from_utf8_lossy(&builtin.stdout), String::from_utf8_lossy(&z3.stdout));
        assert_eq!(finding_keys(&builtin), finding_keys(&z3), "{spec}:\nbuiltin {builtin}\nz3 {z3}");
    }
}

/// The last `--solver` wins, like every other flag: `--solver z3 --solver builtin` must run the
/// built-in solver. This spec is INCONCLUSIVE (exit 1) under the built-in solver only.
#[test]
fn last_solver_flag_wins() {
    if !z3_available() {
        return;
    }
    let spec = "tests/specs/smt/rat_overflow_no_false_contradiction.bspec";
    let run = |flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .arg("check")
            .args(flags)
            .arg(spec)
            .output()
            .unwrap()
            .status
            .code()
    };
    assert_eq!(run(&["--solver", "builtin"]), Some(1));
    assert_eq!(run(&["--solver", "z3"]), Some(0));
    assert_eq!(run(&["--solver", "z3", "--solver", "builtin"]), Some(1));
    assert_eq!(run(&["--solver", "builtin", "--solver", "z3"]), Some(0));
}

#[test]
fn unknown_solver_or_missing_z3_is_an_error() {
    let unknown = check("cvc5", SPECS[0]);
    assert_eq!(unknown.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&unknown.stderr).contains("unknown solver 'cvc5'"));
    // `check --json` still prints a JSON error report.
    assert!(String::from_utf8_lossy(&unknown.stdout).contains("\"errors\":[\"error: unknown solver"));

    let missing = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("BSPEC_Z3", "/nonexistent/z3")
        .args(["check", "--solver", "z3", SPECS[0]])
        .output()
        .unwrap();
    assert_eq!(missing.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("BSPEC_Z3=/nonexistent/z3 does not point to a working z3"));
}
