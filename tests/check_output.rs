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
