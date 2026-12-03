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

fn assert_not_breaking(run: &DiffRun) {
    assert_eq!(run.exit_code, Some(0), "expected no breaking changes\n{}{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("no breaking changes"), "{}", run.stdout);
}

const ACCT: &str = "resource Acct { states { A, B } initial A  k : key  n : int  index(k) }\n";

#[test]
fn tightened_or_new_rules_are_breaking() {
    let old = format!("{ACCT}rule Pos {{ forall a: Acct => a.n >= 0 }}\n");
    let new = format!(
        "{ACCT}rule Pos {{ forall a: Acct => a.n >= 100 }}\n\
         rule Cap {{ forall a: Acct => a.n <= 5000 }}\n"
    );
    let run = run_diff("rule-tighten", &old, &new);
    assert_breaking(&run, &["[BREAKING_TIGHTENED_RULE] (Pos)", "[BREAKING_ADDED_RULE] (Cap)"]);
}

#[test]
fn rules_implied_by_old_rules_are_not_breaking() {
    // Loosened rule, renamed bound variable, a new rule the old ones imply, a new rule about a
    // state that did not exist (no old row can be in it), and a rule over a new resource.
    let old = format!(
        "{ACCT}rule Pos {{ forall a: Acct => a.n >= 100 }}\n\
         rule Same {{ forall a: Acct => a.state == A -> a.n > 1 }}\n"
    );
    let new = "resource Acct { states { A, B, Frozen } initial A  k : key  n : int  index(k) }\n\
               resource Fresh { states { X } initial X  m : int }\n\
               rule Pos { forall a: Acct => a.n >= 0 }\n\
               rule Same { forall other: Acct => other.state == A -> other.n > 1 }\n\
               rule Implied { forall x: Acct => x.n > 50 and x.n + 1 > 0 }\n\
               rule NeverFrozen { forall x: Acct => x.state != Frozen }\n\
               rule FreshPos { forall f: Fresh => f.m > 0 }\n";
    assert_not_breaking(&run_diff("rule-implied", &old, new));
}

#[test]
fn unprovable_rule_change_is_reported_conservatively() {
    // Pairwise (nested quantifier) rules are outside the per-row encoding.
    let old = format!("{ACCT}rule Distinct {{ forall a: Acct => a.n >= 0 }}\n");
    let new = format!("{ACCT}rule Distinct {{ forall a: Acct => forall b: Acct => a.k == b.k -> a.n == b.n }}\n");
    let run = run_diff("rule-unproven", &old, &new);
    assert_breaking(&run, &["[BREAKING_TIGHTENED_RULE] (Distinct) Business rule 'Distinct' changed; could not prove"]);
}

#[test]
fn tightened_permissions_are_breaking() {
    let base = "group Staff\ngroup Admin\nrelation owner(Actor, Acct)\n\
                action Pay(a: Acct, amount: int) { on Ok on Unauthorized }\n\
                action Open(a: Acct) { on Ok on Unauthorized }\n";
    let old = format!("{ACCT}{base}permission P on Pay(actor, a, amount) {{ actor in Staff or owner(actor, a) }}\n");
    let new = format!(
        "{ACCT}{base}permission P on Pay(actor, a, amount) {{ actor in Staff or (owner(actor, a) and amount < 100) }}\n\
         permission Q on Open(actor, a) {{ actor in Admin }}\n"
    );
    let run = run_diff("perm-tighten", &old, &new);
    assert_breaking(&run, &["[BREAKING_TIGHTENED_PERMISSION] (Pay)", "[BREAKING_TIGHTENED_PERMISSION] (Open)"]);
}

#[test]
fn loosened_permissions_are_not_breaking() {
    let base = "group Staff\nrelation owner(Actor, Acct)\n\
                action Pay(a: Acct, amount: int) { on Ok on Unauthorized }\n";
    let old = format!("{ACCT}{base}permission P on Pay(actor, a, amount) {{ owner(actor, a) and amount < 100 }}\n");
    // Renamed parameters, a weaker condition, and an extra alternative permission.
    let new = format!(
        "{ACCT}{base}permission P on Pay(who, acct, amt) {{ owner(who, acct) and amt < 1000 }}\n\
         permission P2 on Pay(actor, a, amount) {{ actor in Staff }}\n"
    );
    assert_not_breaking(&run_diff("perm-loosen", &old, &new));
}

#[test]
fn new_unique_index_is_breaking() {
    let old = "resource U { states { X } initial X  email : key  org : key  index(email) }\n";
    let made_unique = "resource U { states { X } initial X  email : key  org : key  unique index(email) }\n";
    assert_breaking(&run_diff("unique-made", old, made_unique), &["[BREAKING_ADDED_UNIQUE_INDEX] (U) unique index (email)"]);
    let new_unique = "resource U { states { X } initial X  email : key  org : key  index(email)  unique index(org) }\n";
    assert_breaking(&run_diff("unique-new", old, new_unique), &["[BREAKING_ADDED_UNIQUE_INDEX] (U) unique index (org)"]);
    // Uniqueness on `email` already implies uniqueness on `(email, org)`.
    let old_unique = "resource U { states { X } initial X  email : key  org : key  unique index(email) }\n";
    let wider = "resource U { states { X } initial X  email : key  org : key  unique index(email)  unique index(org, email) }\n";
    assert_not_breaking(&run_diff("unique-wider", old_unique, wider));
}

#[test]
fn rules_and_permissions_gaining_states_are_breaking() {
    // A stateless resource gains states (and a ref to a brand-new resource): old rows can be in
    // any state, so rules and permissions about states are not vacuously implied.
    let old = "resource R { n : int }\n\
               action Pay(r: R, amount: int) { on Ok on Unauthorized }\n\
               permission P on Pay(actor, r, amount) { true }\n";
    let new = "resource R { states { A, B } initial A  n : int }\n\
               action Pay(r: R, amount: int) { on Ok on Unauthorized }\n\
               permission P on Pay(actor, r, amount) { r.state == B and amount < 0 }\n\
               rule Big { forall r: R => r.n >= 100 and r.state != B }\n";
    let run = run_diff("stateless-gains-states", old, new);
    assert_breaking(&run, &["[BREAKING_ADDED_RULE] (Big)", "[BREAKING_TIGHTENED_PERMISSION] (Pay)"]);

    let old = "resource T { states { Open } initial Open  n : int }\n";
    let new = "resource N { states { X, Y } initial X }\n\
               resource T { states { Open } initial Open  n : int  link : ref N }\n\
               rule Big { forall t: T => t.n >= 100 or t.link.state == Y }\n";
    assert_breaking(&run_diff("new-ref-resource-state", old, new), &["[BREAKING_ADDED_RULE] (Big)"]);
}

const PAY_BY_STAFF: &str = "action Pay(a: Acct) { on Ok on Unauthorized }\n\
                            permission P on Pay(actor, a) { actor in Staff }\n";

#[test]
fn removed_group_parent_is_breaking() {
    let old = format!("{ACCT}group Staff\ngroup Manager in Staff\n{PAY_BY_STAFF}");
    let new = format!("{ACCT}group Staff\ngroup Manager\n{PAY_BY_STAFF}");
    let run = run_diff("group-parent", &old, &new);
    assert_breaking(&run, &["[BREAKING_REMOVED_GROUP_PARENT] (Manager)", "[BREAKING_TIGHTENED_PERMISSION] (Pay)"]);
    // Adding a parent only grants access.
    assert_not_breaking(&run_diff("group-parent-added", &new, &old));
}

#[test]
fn removed_system_membership_is_breaking() {
    let old = format!("{ACCT}group Staff\nsystem Cron in Staff\n{PAY_BY_STAFF}");
    let left_group = format!("{ACCT}group Staff\nsystem Cron\n{PAY_BY_STAFF}");
    let run = run_diff("system-group", &old, &left_group);
    assert_breaking(&run, &["[BREAKING_REMOVED_SYSTEM_GROUP] (Cron)", "[BREAKING_TIGHTENED_PERMISSION] (Pay)"]);
    let removed = format!("{ACCT}group Staff\n{PAY_BY_STAFF}");
    let run = run_diff("system-removed", &old, &removed);
    assert_breaking(&run, &["[BREAKING_REMOVED_SYSTEM] (Cron)", "[BREAKING_TIGHTENED_PERMISSION] (Pay)"]);
    // Unchanged hierarchy with the same permission text stays clean.
    assert_not_breaking(&run_diff("system-same", &old, &old));
}

#[test]
fn changed_state_map_is_breaking() {
    let spec = |parent: &str| {
        format!(
            "layer product\n\
             resource Account {{ states {{ Active, Frozen }} initial Active  balance : int }}\n\
             rule NonNeg {{ forall a: Account => a.state == Active -> a.balance >= 0 }}\n\
             layer eng refines product\n\
             refine resource Account {{\n    states {{ Overdrawn }}\n    map Overdrawn -> {parent}\n}}\n"
        )
    };
    let run = run_diff("state-map", &spec("Frozen"), &spec("Active"));
    assert_breaking(&run, &["[BREAKING_CHANGED_STATE_MAP] (Account.Overdrawn)", "[BREAKING_TIGHTENED_RULE] (NonNeg)"]);
    assert_not_breaking(&run_diff("state-map-same", &spec("Frozen"), &spec("Frozen")));
}
