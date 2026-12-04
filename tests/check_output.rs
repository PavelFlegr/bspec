//! Regression tests for the output of `bspec-rs check`: finding locations, JSON fields,
//! deduplication across layer views, and a stdout closed early.

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// A temp directory with the given files; removed on drop.
struct TempSpecs {
    dir: PathBuf,
}

impl TempSpecs {
    fn new(case: &str, files: &[(&str, &str)]) -> Self {
        let dir = std::env::temp_dir().join(format!("bspec-check-output-{}-{}", std::process::id(), case));
        std::fs::create_dir_all(&dir).unwrap();
        for (name, src) in files {
            std::fs::write(dir.join(name), src).unwrap();
        }
        Self { dir }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.join(name)
    }
}

impl Drop for TempSpecs {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn check(args: &[&str], spec: &Path) -> (Option<i32>, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("check")
        .args(args)
        .arg(spec)
        .output()
        .expect("failed to run bspec-rs");
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

const IMPORTED_ROOT: &str = "layer root\n\
    resource A { states { X, Y } v: int }\n\
    permission P on F(actor, a) { a.v > 0 and a.v < 0 }\n\
    action F(a: A) { on Unauthorized on NotFound on ResourceUnavailable on Timeout on Ok }\n";

/// Line/col of a finding in an imported file used to be paired with the entry file's name.
#[test]
fn json_findings_name_their_own_file() {
    let specs = TempSpecs::new("imported", &[
        ("root.bspec", IMPORTED_ROOT),
        ("leaf.bspec", "import \"root.bspec\"\nlayer leaf refines root\n"),
    ]);
    let leaf = specs.path("leaf.bspec");
    let (code, stdout, stderr) = check(&["--json"], &leaf);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    let entry = format!("{{\"file\":\"{}\",\"layer\":null,", leaf.display());
    assert!(stdout.starts_with(&entry), "{stdout}");
    let imported = specs.path("root.bspec");
    let finding = format!("\"kind\":\"DEAD_PERMISSION\",\"subject\":\"F\",\"file\":\"{}\",\"line\":4,\"col\":1,", imported.display());
    assert!(stdout.contains(&finding), "{stdout}");
}

/// RULE_CONTRADICTION used to point at 1:1 instead of a rule.
#[test]
fn rule_contradiction_points_at_the_conflicting_rule() {
    let specs = TempSpecs::new("rule-loc", &[(
        "s.bspec",
        "resource A { states { X } v: int }\n\
         rule Pos { forall a: A => a.v > 0 }\n\
         rule Unrelated { true }\n\
         rule Neg { forall a: A => a.v < 0 }\n",
    )]);
    let spec = specs.path("s.bspec");
    let (code, stdout, _) = check(&[], &spec);
    assert_eq!(code, Some(1), "{stdout}");
    assert!(stdout.contains(&format!("[RULE_CONTRADICTION] {}:4:1 (Rules)", spec.display())), "{stdout}");
    assert!(stdout.contains("once rule 'Neg' is added"), "{stdout}");
}

const SHARED_ANCESTOR_FINDING: &str = "layer product\n\
    resource A { states { X, Y } v: int }\n\
    rule BROKEN { forall a: A => a.v > 0 and a.v < 0 }\n\
    layer analysis refines product\n\
    layer ops refines product\n";

/// Every leaf view used to print and count the same ancestor finding again.
#[test]
fn ancestor_findings_are_reported_once_across_leaf_views() {
    let specs = TempSpecs::new("dedupe", &[("s.bspec", SHARED_ANCESTOR_FINDING)]);
    let spec = specs.path("s.bspec");

    let (code, stdout, _) = check(&[], &spec);
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[RULE_CONTRADICTION]").count(), 1, "{stdout}");
    assert!(stdout.contains("[layer=ops], all already reported for an earlier layer view"), "{stdout}");

    let (code, stdout, _) = check(&["--json"], &spec);
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("\"kind\":\"RULE_CONTRADICTION\"").count(), 1, "{stdout}");
    assert!(stdout.contains("\"layer\":\"analysis\""), "{stdout}");
    assert!(stdout.contains("\"layer\":\"ops\""), "{stdout}");
    assert!(stdout.contains("\"finding_count\":0,\"already_reported\":1}"), "{stdout}");
}

/// Two leaves each declare their own rule `R`; the l2 violation has the same text and location
/// as l1's, and used to be merged into it.
#[test]
fn same_message_about_different_rules_is_reported_per_view() {
    let specs = TempSpecs::new("dedupe-rule-identity", &[(
        "s.bspec",
        "layer base\n\
         resource A { states { X } v: int }\n\
         action F(a: A) { on NotFound on ResourceUnavailable on Timeout on ConcurrencyConflict on Ok { tx locks(a) { a.v = 5 } } }\n\
         layer l1 refines base\n\
         rule R { forall a: A => a.v <= 3 }\n\
         layer l2 refines base\n\
         rule R { forall a: A => a.v <= 4 }\n",
    )]);
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[INVARIANT_VIOLATION]").count(), 2, "{stdout}");
}

/// Both views blame the shared rule B, but for different rule sets (L1+B, L2+B); the l2
/// contradiction used to be hidden as "already reported".
#[test]
fn contradictions_of_different_rule_sets_are_reported_per_view() {
    let specs = TempSpecs::new("dedupe-rule-set", &[(
        "s.bspec",
        "layer base\n\
         resource A { states { X } v: int }\n\
         layer l1 refines base\n\
         rule L1 { forall a: A => a.v < 0 }\n\
         layer l2 refines base\n\
         rule L2 { forall a: A => a.v < -5 }\n\
         layer base\n\
         rule B { forall a: A => a.v >= 0 }\n",
    )]);
    let (code, stdout, _) = check(&["--json"], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("\"kind\":\"RULE_CONTRADICTION\"").count(), 2, "{stdout}");
    assert_eq!(stdout.matches("\"already_reported\":0}").count(), 2, "{stdout}");
}

/// The base contradiction R1+R3 does not involve l1's own rule R2, which only happens to be
/// declared between them in l1's view; it used to be printed once per leaf.
#[test]
fn contradiction_among_base_rules_is_reported_once_despite_interleaved_leaf_rule() {
    let specs = TempSpecs::new("dedupe-contradiction-core", &[(
        "s.bspec",
        "layer base\n\
         resource A { states { X } v: int }\n\
         rule R1 { forall a: A => a.v > 5 }\n\
         layer l1 refines base\n\
         rule R2 { forall a: A => a.v > 1 }\n\
         layer l2 refines base\n\
         layer base\n\
         rule R3 { forall a: A => a.v < 3 }\n",
    )]);
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[RULE_CONTRADICTION]").count(), 1, "{stdout}");
    assert!(stdout.contains("[layer=l2], all already reported for an earlier layer view"), "{stdout}");
}

/// Each leaf adds fault Boom to the shared action F with its own `refine action`; fixing l1's
/// refinement does not fix l2's, so the finding is reported in both views. It used to be
/// printed for l1 only, l2's counted as "already reported".
#[test]
fn findings_caused_by_different_leaf_refinements_are_reported_per_view() {
    let spec = |l1_branches: &str| {
        format!(
            "layer base\n\
             resource A {{ states {{ X }} v: int }}\n\
             action F(a: A) {{ on NotFound on ResourceUnavailable on Timeout on ConcurrencyConflict on Ok }}\n\
             layer l1 refines base\n\
             refine action F faults {{ Boom }} {{ {l1_branches} }}\n\
             layer l2 refines base\n\
             refine action F faults {{ Boom }} {{ }}\n"
        )
    };
    let specs = TempSpecs::new("dedupe-refinement", &[("both.bspec", &spec("")), ("one.bspec", &spec("on Boom"))]);
    let (code, stdout, _) = check(&[], &specs.path("both.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[UNHANDLED_EDGE_CASE]").count(), 2, "{stdout}");
    assert!(!stdout.contains("already reported"), "{stdout}");
    // Handling Boom in l1 leaves exactly l2's finding.
    let (code, stdout, _) = check(&[], &specs.path("one.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[UNHANDLED_EDGE_CASE]").count(), 1, "{stdout}");
}

/// A shared action with no leaf refinement is still one finding.
#[test]
fn findings_of_an_unrefined_shared_action_are_reported_once() {
    let specs = TempSpecs::new("dedupe-unrefined", &[(
        "s.bspec",
        "layer base\n\
         resource A { states { X } v: int }\n\
         action F(a: A) faults { Boom } { on NotFound on ResourceUnavailable on Timeout on ConcurrencyConflict on Ok }\n\
         layer l1 refines base\n\
         layer l2 refines base\n",
    )]);
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[UNHANDLED_EDGE_CASE]").count(), 1, "{stdout}");
    assert!(stdout.contains("[layer=l2], all already reported for an earlier layer view"), "{stdout}");
}

/// The error report used the bare path while the success report used the view name.
#[test]
fn json_error_report_has_the_same_file_and_layer_fields() {
    let specs = TempSpecs::new("error-json", &[("s.bspec", SHARED_ANCESTOR_FINDING)]);
    let spec = specs.path("s.bspec");
    let (code, stdout, _) = check(&["--json", "--layer", "nope"], &spec);
    assert_eq!(code, Some(2), "{stdout}");
    let expected = format!("{{\"file\":\"{}\",\"layer\":\"nope\",\"scope\":3,\"errors\":[", spec.display());
    assert!(stdout.starts_with(&expected), "{stdout}");

    let (_, stdout, _) = check(&["--json", "--layer", "ops"], &spec);
    let expected = format!("{{\"file\":\"{}\",\"layer\":\"ops\",\"scope\":3,\"findings\":[", spec.display());
    assert!(stdout.starts_with(&expected), "{stdout}");
}

/// `bspec-rs check ... | head` used to panic on the broken pipe.
#[test]
fn closed_stdout_exits_quietly() {
    let mut rules = String::from("resource A { states { X } v: int }\n");
    for i in 0..400 {
        // Each action has an unsatisfiable permission: one long finding per action.
        rules.push_str(&format!(
            "permission P{i} on F{i}(actor, a) {{ a.v > 0 and a.v < 0 }}\n\
             action F{i}(a: A) {{ on Unauthorized on NotFound on ResourceUnavailable on Timeout on Ok }}\n"
        ));
    }
    let specs = TempSpecs::new("epipe", &[("s.bspec", &rules)]);
    let mut child = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("check")
        .arg(specs.path("s.bspec"))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to run bspec-rs");
    // Close the read end before the report is written, like `head` exiting early.
    drop(child.stdout.take());
    let mut stderr = String::new();
    child.stderr.take().unwrap().read_to_string(&mut stderr).unwrap();
    let status = child.wait().unwrap();
    assert!(!stderr.contains("panicked"), "{stderr}");
    assert_eq!(status.code(), Some(1), "{stderr}");
}

/// The counterexample of an invariant violation shows the values the flow computed for every
/// cell of the row (not arbitrary values for cells the check did not need), and the finding
/// points at the write that broke the rule, not the row's last write.
#[test]
fn invariant_counterexample_shows_computed_cells_and_blames_the_breaking_write() {
    let src = "subsystem S\nlayer test\n\
        resource Account {\n states { Active }\n initial Active\n balance : int\n note : int\n}\n\
        rule NonNeg { forall a: Account => a.balance >= 0 }\n\
        action W(a: Account) -> int {\n on NotFound\n on ConcurrencyConflict\n on ResourceUnavailable\n on Timeout\n on Ok {\n\
          if a.note == 1 {\n a.balance = a.balance - 100\n return 0\n }\n a.note = 2\n }\n}\n";
    let specs = TempSpecs::new("counterexample", &[("s.bspec", src)]);
    let spec = specs.path("s.bspec");
    let (code, stdout, _) = check(&[], &spec);
    assert_eq!(code, Some(1), "{stdout}");
    let finding = stdout.lines().find(|l| l.starts_with("[INVARIANT_VIOLATION]")).expect(&stdout);
    // Line 17 is `a.balance = a.balance - 100`; line 20 (`a.note = 2`) did not break the rule.
    assert!(finding.contains("s.bspec:17:"), "{stdout}");
    assert!(stdout.contains("\"post\":{\"state\":\"Active\",\"balance\":"), "{stdout}");
    assert!(stdout.contains(",\"note\":1}}"), "{stdout}");
}

/// A flow writing a cell both under a row lock and without one used to be reported at its
/// first (locked) write; the race comes from the unlocked one.
#[test]
fn write_race_points_at_the_unlocked_write() {
    let spec = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/verify/write_race_located_at_unlocked_write.bspec");
    let source = std::fs::read_to_string(&spec).unwrap();
    let unlocked_line = source.lines().position(|l| l.contains("b.balance = 2")).unwrap() + 1;
    let (_, stdout, _) = check(&[], &spec);
    let race = stdout.lines().find(|l| l.starts_with("[CONCURRENT_WRITE_RACE]")).expect("race reported");
    assert!(race.contains(&format!(".bspec:{}:", unlocked_line)), "{}", race);
}

/// An undecided invariant check used to be dropped whenever any rule was violated at the same
/// location, and its message did not say which rule it was about.
#[test]
fn undecided_rule_is_reported_beside_another_rules_violation() {
    let spec = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/verify/inconclusive_other_rule_at_violation.bspec");
    let source = std::fs::read_to_string(&spec).unwrap();
    let write_line = source.lines().position(|l| l.contains("a.balance = k")).unwrap() + 1;
    let (_, stdout, _) = check(&[], &spec);
    let at_write = format!(".bspec:{}:", write_line);
    let findings: Vec<&str> = stdout.split("\n\n").filter(|f| f.contains(&at_write)).collect();
    assert!(findings.iter().any(|f| f.starts_with("[INVARIANT_VIOLATION]") && f.contains("rule 'NonNeg'")), "{stdout}");
    assert!(findings.iter().any(|f| f.starts_with("[INCONCLUSIVE]") && f.contains("rule 'Big'")), "{stdout}");
}

/// Each leaf adds its own permission to the base action `Pull`; l2's confused deputy (fixed by
/// editing l2's permission) used to be counted as already reported for l1.
#[test]
fn findings_caused_by_different_leaf_permissions_are_reported_per_view() {
    let specs = TempSpecs::new("dedupe-permission", &[(
        "s.bspec",
        "layer base\n\
         group Customer\n\
         resource Account { states { Active } initial Active balance : int }\n\
         relation owner(Actor, Account)\n\
         action Pull(src: Account) { on Unauthorized on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
           on Ok { tx \"Pull\" locks(src) { src.balance = src.balance - 100 } } }\n\
         layer l1 refines base\n\
         permission P1 on Pull(actor, src) { actor in Customer }\n\
         layer l2 refines base\n\
         permission P2 on Pull(actor, src) { actor in Customer }\n",
    )]);
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[CONFUSED_DEPUTY]").count(), 2, "{stdout}");
    assert!(!stdout.contains("already reported"), "{stdout}");
}

const LIVENESS_BASE: &str = "layer base\n\
    resource Job { states { Queued, Stuck, Done } initial Queued }\n\
    liveness L_JOB_FINISHES { Job: Queued ~> Done }\n\
    action Finish(j: Job) { on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
      on Ok { tx \"Fin\" locks(j) { assume j.state == Queued  j.state = Done } } }\n";

fn staller(name: &str) -> String {
    format!(
        "action {name}(j: Job) {{ on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
           on Ok {{ tx \"S\" locks(j) {{ assume j.state == Queued  j.state = Stuck }} }} }}\n"
    )
}

/// Each leaf adds its own action that strands jobs in `Stuck`; removing l1's does not fix l2,
/// but l2's liveness violation used to be counted as already reported for l1.
#[test]
fn liveness_broken_by_different_leaf_flows_is_reported_per_view() {
    let src = format!("{LIVENESS_BASE}layer l1 refines base\n{}layer l2 refines base\n{}", staller("StallA"), staller("StallB"));
    let specs = TempSpecs::new("dedupe-liveness", &[("s.bspec", &src)]);
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[LIVENESS_VIOLATION]").count(), 2, "{stdout}");
    assert!(!stdout.contains("already reported"), "{stdout}");
}

/// A liveness property broken by a base flow alone is still one finding.
#[test]
fn liveness_broken_by_a_shared_flow_is_reported_once() {
    let src = format!("{LIVENESS_BASE}{}layer l1 refines base\nlayer l2 refines base\n", staller("Stall"));
    let specs = TempSpecs::new("dedupe-liveness-shared", &[("s.bspec", &src)]);
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[LIVENESS_VIOLATION]").count(), 1, "{stdout}");
    assert!(stdout.contains("[layer=l2], all already reported for an earlier layer view"), "{stdout}");
}

/// Finding the minimal contradiction core re-ran the whole verifier once per earlier rule and
/// per view: 300 rules in 3 leaf views took ~30 s. The core is now computed once per rule list,
/// with O(k log n) satisfiability checks.
#[test]
fn contradiction_core_of_many_rules_is_cheap() {
    let mut src = String::from("layer base\nresource R { states { A } initial A\n");
    for i in 1..=300 {
        src.push_str(&format!("  f{i} : int\n"));
    }
    src.push_str("}\n");
    for i in 1..=300 {
        src.push_str(&format!("rule Q{i} {{ forall r: R => r.f{i} >= {i} }}\n"));
    }
    src.push_str("rule Z1 { forall r: R => r.f1 <= 0 }\n");
    for leaf in 1..=3 {
        src.push_str(&format!("layer l{leaf} refines base\nrule L{leaf} {{ forall r: R => r.f2 >= 0 }}\n"));
    }
    let specs = TempSpecs::new("contradiction-core-cost", &[("s.bspec", &src)]);
    let started = std::time::Instant::now();
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    let elapsed = started.elapsed();
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[RULE_CONTRADICTION]").count(), 1, "{stdout}");
    assert!(elapsed < std::time::Duration::from_secs(10), "took {elapsed:?}");
}

/// Each leaf repeats `system Vendor` with groups of its own; making l1's line
/// `in InternalSystem` would fix only l1's egress, but l2's used to count as already reported.
#[test]
fn findings_depending_on_different_leaf_system_lines_are_reported_per_view() {
    let specs = TempSpecs::new("dedupe-system-line", &[(
        "s.bspec",
        "layer base\n\
         group InternalSystem\n\
         group Partner\n\
         system Pay in InternalSystem\n\
         system Vendor\n\
         resource A { states { X } ssn : pii int }\n\
         action Vendor.F(n: int) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
         action Pay.G(a: A) { on NotFound on ResourceUnavailable on Timeout on Ok { call Vendor.F(a.ssn) } }\n\
         layer l1 refines base\n\
         system Vendor in Partner\n\
         layer l2 refines base\n\
         system Vendor in Partner\n",
    )]);
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[PII_EGRESS]").count(), 2, "{stdout}");
    assert!(!stdout.contains("already reported"), "{stdout}");
}

/// Runs `check` on a one-file spec and asserts that `kind` is reported `per_view` times (once
/// per leaf view, or once in all) without or with an "already reported" note.
fn assert_dedupe(case: &str, src: &str, kind: &str, per_view: bool) {
    let specs = TempSpecs::new(case, &[("s.bspec", src)]);
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    let expected = if per_view { 2 } else { 1 };
    assert_eq!(stdout.matches(&format!("[{kind}]")).count(), expected, "{stdout}");
    assert_eq!(stdout.contains("already reported"), !per_view, "{stdout}");
}

const TOCTOU_BASE: &str = "layer base\n\
    system Core\n\
    system Remote\n\
    resource A { states { X, Y } initial X n : int }\n\
    action Remote.Ping(k: int) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
    action Core.G(a: A) { on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
      on Ok { assume a.state == X call Remote.Ping(1) tx \"w\" locks(a) { a.n = 1 } } }\n";

const MOVER: &str = "action Core.Mover(a: A) { on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
    on Ok { tx \"m\" locks(a) { a.state = Y } } }\n";

/// Each leaf declares its own `Mover` that interleaves with the base flow `G`; deleting l1's
/// fixes l1 only, but l2's TOCTOU used to count as already reported.
#[test]
fn toctou_caused_by_different_leaf_flows_is_reported_per_view() {
    let src = format!("{TOCTOU_BASE}layer l1 refines base\n{MOVER}layer l2 refines base\n{MOVER}");
    assert_dedupe("dedupe-toctou", &src, "TOCTOU_INTERLEAVING_BUG", true);
}

#[test]
fn toctou_caused_by_a_shared_flow_is_reported_once() {
    let src = format!("{TOCTOU_BASE}{MOVER}layer l1 refines base\nlayer l2 refines base\n");
    assert_dedupe("dedupe-toctou-shared", &src, "TOCTOU_INTERLEAVING_BUG", false);
}

/// Each leaf adds its own writer of the cell the base flow `W1` writes.
#[test]
fn write_race_with_different_leaf_flows_is_reported_per_view() {
    let writer = |name: &str| format!("action {name}(a: A) {{ on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout on Ok {{ a.n = 1 }} }}\n");
    let src = format!(
        "layer base\nresource A {{ states {{ X }} initial X n : int }}\n{}layer l1 refines base\n{}layer l2 refines base\n{}",
        writer("W1"),
        writer("W2"),
        writer("W2")
    );
    let specs = TempSpecs::new("dedupe-race", &[("s.bspec", &src)]);
    let (_, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(stdout.matches("[CONCURRENT_WRITE_RACE]").count(), 2, "{stdout}");
}

/// The base flow deletes accounts; each leaf adds its own `ref` from `Card` to `Account`.
#[test]
fn dangling_reference_through_different_leaf_refs_is_reported_per_view() {
    let src = "layer base\n\
        resource Account { states { Active } initial Active }\n\
        resource Card { states { Active } initial Active }\n\
        action Close(a: Account) { on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
          on Ok { tx \"C\" locks(a) { delete a } } }\n\
        layer l1 refines base\n\
        refine resource Card { acct : Account }\n\
        layer l2 refines base\n\
        refine resource Card { acct : Account }\n";
    assert_dedupe("dedupe-dangling", src, "DANGLING_REFERENCE", true);
}

/// Each leaf marks the queried resource's field `pii` on its own.
#[test]
fn pii_egress_of_different_leaf_pii_marks_is_reported_per_view() {
    let src = "layer root\n\
        system Mailer\n\
        resource U { states { X } email: key  k : int index (k) }\n\
        action Mailer.Send(k: key) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
        action Notify(n: int) { on NotFound on ResourceUnavailable on Timeout\n\
          on Ok { let u = query U by(k == n) call Mailer.Send(u.email) } }\n\
        layer l1 refines root\n\
        refine resource U { email: pii key }\n\
        layer l2 refines root\n\
        refine resource U { email: pii key }\n";
    assert_dedupe("dedupe-pii", src, "PII_EGRESS", true);
}

const DEAD_BASE: &str = "layer base\n\
    resource A { states { X } n : int }\n\
    resource Z { states { X } m : int }\n\
    action F(a: A) { on Unauthorized on NotFound on ResourceUnavailable on Timeout on Ok }\n";

/// The base permission is dead on its own; each leaf adds an unrelated rule. That used to make
/// the context (every rule) differ per leaf, so the one base finding was printed per leaf.
#[test]
fn dead_permission_ignores_unrelated_leaf_rules() {
    let src = format!(
        "{DEAD_BASE}permission P on F(actor, a) {{ a.n > 1 and a.n < 0 }}\n\
         layer l1 refines base\nrule u1 {{ forall z: Z => z.m > 0 }}\n\
         layer l2 refines base\nrule u2 {{ forall z: Z => z.m > 0 }}\n"
    );
    assert_dedupe("dedupe-dead-unrelated", &src, "DEAD_PERMISSION", false);
}

/// Each leaf's own rule kills the base permission: one fix per leaf.
#[test]
fn dead_permission_caused_by_different_leaf_rules_is_reported_per_view() {
    let src = format!(
        "{DEAD_BASE}permission P on F(actor, a) {{ a.n > 1 }}\n\
         layer l1 refines base\nrule u1 {{ forall a: A => a.n < 0 }}\n\
         layer l2 refines base\nrule u2 {{ forall a: A => a.n < 0 }}\n"
    );
    assert_dedupe("dedupe-dead-leaf-rules", &src, "DEAD_PERMISSION", true);
}

const DEAD_BRANCH_BASE: &str = "layer base\n\
    group Staff\n\
    resource A { states { X } initial X n : int t : int }\n\
    permission P on F(actor, a) { actor in Staff }\n\
    action F(a: A) { on Unauthorized on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
      on Ok { tx \"F\" locks(a) { if a.n < 0 { a.t = 0 } } } }\n";

/// Each leaf's own rule makes the base `if` dead: one fix per leaf. l2's finding used to be
/// counted as already reported for l1.
#[test]
fn dead_branch_caused_by_different_leaf_rules_is_reported_per_view() {
    let src = format!(
        "{DEAD_BRANCH_BASE}layer l1 refines base\nrule R1 {{ forall x: A => x.n >= 0 }}\n\
         layer l2 refines base\nrule R2 {{ forall x: A => x.n >= 5 }}\n"
    );
    assert_dedupe("dedupe-dead-branch", &src, "DEAD_BRANCH", true);
}

#[test]
fn dead_branch_caused_by_a_base_rule_is_reported_once() {
    let src = format!("{DEAD_BRANCH_BASE}rule R {{ forall x: A => x.n >= 0 }}\nlayer l1 refines base\nlayer l2 refines base\n");
    assert_dedupe("dedupe-dead-branch-shared", &src, "DEAD_BRANCH", false);
}

/// Each leaf's own rule makes `Close` unable to fire, breaking the base liveness property.
#[test]
fn liveness_broken_by_different_leaf_rules_is_reported_per_view() {
    let src = "layer base\n\
        resource A { states { Open, Done } initial Open n : int }\n\
        liveness L { A: Open ~> Done }\n\
        event Close(a: A) { on Open { tx \"C\" locks(a) { assume a.n > 0  a.state = Done } } on Done }\n\
        layer l1 refines base\nrule R1 { forall x: A => x.n <= 0 }\n\
        layer l2 refines base\nrule R2 { forall x: A => x.n < 0 - 7 }\n";
    assert_dedupe("dedupe-liveness-rules", src, "LIVENESS_VIOLATION", true);
}

/// 30 base permissions killed by one of 21 base rules, in 60 leaf views with rules of their own:
/// each finding is listed once. The rule cores used to share a 3 s wall-clock budget, so how
/// many findings were merged (and the output) changed from run to run.
#[test]
fn dead_permission_cores_are_deterministic_across_many_views() {
    let mut src = String::from("layer base\ngroup Staff\nresource A { states { X } n : int t : int }\n");
    for i in 0..20 {
        src.push_str(&format!("rule B{i} {{ forall x: A => x.n >= {i} or x.t != {i} }}\n"));
    }
    src.push_str("rule Core { forall x: A => x.n >= 0 }\n");
    for i in 0..30 {
        src.push_str(&format!(
            "permission P{i} on F{i}(actor, a) {{ actor in Staff and a.n < 0 - {i} }}\n\
             action F{i}(a: A) {{ on Unauthorized on NotFound on ResourceUnavailable on Timeout on Ok }}\n"
        ));
    }
    for leaf in 0..60 {
        src.push_str(&format!("layer l{leaf} refines base\n"));
        for r in 0..25 {
            src.push_str(&format!("rule L{leaf}_{r} {{ forall x: A => x.t >= {r} - 100 or x.n > {} }}\n", r + leaf));
        }
    }
    let specs = TempSpecs::new("dead-permission-many-views", &[("s.bspec", &src)]);
    let mut outputs = Vec::new();
    for _ in 0..2 {
        let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
        assert_eq!(code, Some(1), "{stdout}");
        assert_eq!(stdout.matches("[DEAD_PERMISSION]").count(), 30, "{stdout}");
        outputs.push(stdout);
    }
    assert_eq!(outputs[0], outputs[1]);
}

/// A base `spawn E` of an event only the leaf declares fails in both views: plainly unknown in
/// the base view, a writer-layer error in the leaf view. It used to be reported twice at one
/// location, the less helpful message first.
#[test]
fn reference_error_is_reported_once_with_the_writer_layer_message() {
    let specs = TempSpecs::new("writer-layer-error", &[(
        "s.bspec",
        "layer base\n\
         resource A { states { X } }\n\
         action F() { on Ok { spawn E() } }\n\
         layer leaf refines base\n\
         event E() { }\n",
    )]);
    let (code, stdout, stderr) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(2), "{stdout}{stderr}");
    assert_eq!(stderr.lines().filter(|l| l.contains("semantic error")).count(), 1, "{stderr}");
    assert!(stderr.contains("unknown event 'E': only a lower layer declares it"), "{stderr}");
}

/// Each leaf puts the base's `system Pay` into `InternalSystem` with its own `system` line;
/// that line is what makes the base rules contradict and the permission dead. Fixing leaf
/// a's line does not fix b's, so both findings are reported in both views. They used to be
/// merged into a's view: the dedupe context and the rule-core question ignored system lines.
#[test]
fn findings_caused_by_each_leafs_own_system_line_are_reported_per_view() {
    let specs = TempSpecs::new("dedupe-system-lines", &[(
        "s.bspec",
        "layer base\n\
         group InternalSystem\n\
         system Pay\n\
         resource Transfer { states { Pending } initiator : ref Actor amount : int }\n\
         rule R1 { exists t: Transfer => t.initiator == Pay }\n\
         rule R2 { forall t: Transfer => !(t.initiator in InternalSystem) }\n\
         permission P on Go(actor, t) { actor == Pay and !(actor in InternalSystem) }\n\
         action Go(t: Transfer) { on Unauthorized on NotFound on ResourceUnavailable on Timeout on Ok }\n\
         layer a refines base\n\
         system Pay in InternalSystem\n\
         layer b refines base\n\
         system Pay in InternalSystem\n",
    )]);
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[RULE_CONTRADICTION]").count(), 2, "{stdout}");
    assert_eq!(stdout.matches("[DEAD_PERMISSION]").count(), 2, "{stdout}");
    assert!(!stdout.contains("already reported"), "{stdout}");
}

/// Leaf a's system line makes rule R1 kill the permission; leaf b kills it with its own rule
/// Rb (R1 does not, Pay is not internal there). The core {R1} found in a's view was reused in
/// b's, so b's own finding was merged into a's.
#[test]
fn dead_permission_core_is_not_reused_across_different_system_lines() {
    let specs = TempSpecs::new("dedupe-dead-permission-core-system", &[(
        "s.bspec",
        "layer base\n\
         group InternalSystem\n\
         resource Transfer { states { Pending } initiator : ref Actor amount : int }\n\
         rule R1 { forall t: Transfer => t.amount >= 0 or !(t.initiator in InternalSystem) }\n\
         action Go(t: Transfer) { on Unauthorized on NotFound on ResourceUnavailable on Timeout on Ok }\n\
         permission P on Go(actor, t) { t.amount < 0 and t.initiator == Pay }\n\
         system Pay\n\
         layer a refines base\n\
         system Pay in InternalSystem\n\
         layer b refines base\n\
         rule Rb { forall t: Transfer => t.amount >= 0 }\n",
    )]);
    let (code, stdout, _) = check(&[], &specs.path("s.bspec"));
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(stdout.matches("[DEAD_PERMISSION]").count(), 2, "{stdout}");
    assert!(!stdout.contains("already reported"), "{stdout}");
}

const GROUP_TEST_BASE: &str = "layer base\n\
    group Staff\n\
    group Customer\n\
    resource A { states { X } initial X n : int }\n\
    permission P on F(actor, a) { actor in Customer and !(actor in Customer) }\n\
    action F(a: A) { on Unauthorized on NotFound on ResourceUnavailable on Timeout on Ok }\n";

/// `actor in Customer` cannot hold for a system outside `Customer`, so each leaf adding its own
/// unrelated system must not split the base's dead permission into one finding per leaf.
#[test]
fn group_test_does_not_depend_on_systems_outside_the_group() {
    let leaf = |n: u8| format!("layer l{n} refines base\nsystem Core{n}\naction Core{n}.G(a: A) {{ on NotFound on ResourceUnavailable on Timeout on Ok }}\n");
    let src = format!("{GROUP_TEST_BASE}{}{}", leaf(1), leaf(2));
    assert_dedupe("dedupe-group-unrelated-systems", &src, "DEAD_PERMISSION", false);
}

/// A leaf putting its own system into the tested group (directly or through a subgroup) does
/// change what `actor in Customer` means there, so that finding stays per view.
#[test]
fn group_test_depends_on_each_leafs_members_of_the_group() {
    let src = format!(
        "{GROUP_TEST_BASE}layer l1 refines base\ngroup Vip in Customer\nsystem Bot1 in Vip\nlayer l2 refines base\nsystem Bot2 in Customer\n"
    );
    assert_dedupe("dedupe-group-member-systems", &src, "DEAD_PERMISSION", true);
}
