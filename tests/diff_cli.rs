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
    run_diff_with_args(case, &[], old_src, new_src)
}

/// `bspec-rs diff --layer <layer>`: compares only that layer view.
fn run_diff_in_layer(case: &str, layer: &str, old_src: &str, new_src: &str) -> DiffRun {
    run_diff_with_args(case, &["--layer", layer], old_src, new_src)
}

fn run_diff_with_args(case: &str, args: &[&str], old_src: &str, new_src: &str) -> DiffRun {
    let dir = std::env::temp_dir().join(format!("bspec-diff-{}-{}", std::process::id(), case));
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
            "[BREAKING_REMOVED_RELATION] (member)",
        ],
    );
    // Removing a rule or the only permission is loosening it to `true`: not breaking.
    assert!(!run.stdout.contains("KeepMe") && !run.stdout.contains("(P)"), "{}", run.stdout);
}

#[test]
fn removing_rules_and_permissions_is_like_loosening_them_to_true() {
    let base = "group Staff\nrelation owner(Actor, Acct)\naction Pay(a: Acct) { on Ok on Unauthorized }\n";
    let old = format!(
        "{ACCT}{base}rule Pos {{ forall a: Acct => a.n >= 0 }}\n\
         permission P on Pay(actor, a) {{ owner(actor, a) }}\n"
    );
    let loosened = format!("{ACCT}{base}rule Pos {{ true }}\npermission P on Pay(actor, a) {{ true }}\n");
    let removed = format!("{ACCT}{base}");
    assert_not_breaking(&run_diff("loosen-to-true", &old, &loosened));
    assert_not_breaking(&run_diff("remove-rule-perm", &old, &removed));
    // Removing one of two alternative permissions rejects callers only it admitted.
    let two = format!("{old}permission Q on Pay(actor, a) {{ actor in Staff }}\n");
    assert_breaking(&run_diff("remove-alternative", &two, &old), &["[BREAKING_TIGHTENED_PERMISSION] (Pay)"]);
}

#[test]
fn renamed_rules_and_permissions_are_not_removals() {
    // The pairwise rule is outside the implication encoding: only rename detection keeps it
    // from being reported as a new, unprovable rule.
    let base = "relation owner(Actor, Acct)\naction Pay(a: Acct) { on Ok on Unauthorized }\n";
    let rules = |pos: &str, pair: &str, perm: &str| {
        format!(
            "{ACCT}{base}rule {pos} {{ forall a: Acct => a.n >= 0 }}\n\
             rule {pair} {{ forall a: Acct => forall b: Acct => a.k == b.k -> a.n == b.n }}\n\
             permission {perm} on Pay(actor, a) {{ owner(actor, a) }}\n"
        )
    };
    let run = run_diff("rename", &rules("R_NON_NEG", "Pair", "P"), &rules("R_NONNEG", "PairRenamed", "P2"));
    assert_not_breaking(&run);
}

#[test]
fn newly_required_fault_handling_is_breaking() {
    // Dropping `best_effort`: callers of Notify must now handle Boom.
    let notify = |best_effort: &str| {
        format!(
            "system S\nsystem T\naction T.Notify(n: int) {best_effort} faults {{ Boom }} {{ on Boom on Ok }}\n\
             action S.Do(n: int) {{ on Ok {{ call T.Notify(n) }} }}\n"
        )
    };
    let run = run_diff("best-effort", &notify("best_effort"), &notify(""));
    assert_breaking(&run, &["[BREAKING_ADDED_CALLER_FAULT] (T.Notify) Action 'T.Notify' is no longer `best_effort`"]);
    assert_not_breaking(&run_diff("best-effort-added", &notify(""), &notify("best_effort")));

    // A layer makes F raise a fault its callers did not have to handle. (A delegated fault
    // must be declared by the delegating layer, so the old spec has neither.)
    let layered = |fault_handler: &str, eng: &str| {
        format!(
            "layer analysis\nresource A {{ states {{ X }} }}\n\
             action F(a: A) {{ on NotFound on ResourceUnavailable on Timeout on Ok {fault_handler} }}\n\
             action G(a: A) {{ on NotFound on ResourceUnavailable on Timeout on Ok {{ call F(a) }} }}\n\
             layer eng refines analysis\n{eng}\n\
             layer ops refines analysis\n"
        )
    };
    let raises = "delegate to analysis { action F { RailTimeout } }\nrefine action F faults { RailTimeout } { }";
    let run = run_diff("refined-fault", &layered("", ""), &layered("on RailTimeout", raises));
    assert_breaking(&run, &["[BREAKING_ADDED_CALLER_FAULT] (F) Action 'F' now raises fault 'RailTimeout'"]);
}

#[test]
fn weakened_guarantees_are_breaking() {
    let job = "resource J { states { Open, Done, Gone } initial Open }\n";
    let event = |idempotency: &str| format!("{job}event Ping(j: J, k: key) {idempotency} {{ on Open on Done on Gone }}\n");
    let run = run_diff("event-key", &event("idempotent key(k)"), &event("idempotent"));
    assert_breaking(&run, &["[BREAKING_WEAKENED_IDEMPOTENCY] (Ping) Event 'Ping' changed or removed its idempotency key"]);

    let live = format!("{job}liveness L {{ J: Open ~> Done }}\n");
    assert_breaking(&run_diff("liveness-removed", &live, job), &["[BREAKING_REMOVED_LIVENESS] (L)"]);
    let more_targets = format!("{job}liveness L {{ J: Open ~> Done | Gone }}\n");
    assert_breaking(&run_diff("liveness-weakened", &live, &more_targets), &["[BREAKING_WEAKENED_LIVENESS] (L)"]);
    // Fewer targets, or the same promise under another name, is not weaker.
    assert_not_breaking(&run_diff("liveness-stronger", &more_targets, &live));
    assert_not_breaking(&run_diff("liveness-renamed", &live, &live.replace("liveness L", "liveness L2")));

    let user = |email: &str| format!("resource U {{ states {{ A }} initial A  email : {email} }}\n");
    let run = run_diff("pii", &user("pii key"), &user("key"));
    assert_breaking(&run, &["[BREAKING_REMOVED_PII] (U.email)"]);
    assert_not_breaking(&run_diff("pii-added", &user("key"), &user("pii key")));
}

#[test]
fn swapped_parameters_are_breaking() {
    let account = "resource Account { states { A } initial A  n : int }\n";
    let action = |params: &str| format!("{account}action Move({params}, n: int) {{ on Ok }}\nevent Moved({params}) {{ on A }}\n");
    let run = run_diff("swap", &action("src: Account, dst: Account"), &action("dst: Account, src: Account"));
    assert_breaking(&run, &["[BREAKING_REORDERED_PARAMS] (Move)", "[BREAKING_REORDERED_PARAMS] (Moved)"]);
    // Renaming parameters keeps every position.
    assert_not_breaking(&run_diff("rename-params", &action("src: Account, dst: Account"), &action("a: Account, b: Account")));
}

#[test]
fn new_refinement_state_keeps_unchanged_rules_proven() {
    // Adding `Dormant -> Frozen` changes what `a.state == Frozen` means, but no rule or
    // permission here is about Frozen, and existing rows cannot be Dormant.
    let spec = |states: &str, maps: &str| {
        format!(
            "layer product\n\
             resource Account {{ states {{ Active, Frozen }} initial Active  balance : int }}\n\
             rule NonNeg {{ forall a: Account => a.state == Active -> a.balance >= 0 }}\n\
             rule FrozenEmpty {{ forall a: Account => a.state == Frozen -> a.balance == 0 }}\n\
             relation owner(Actor, Account)\n\
             permission P on Pay(actor, a) {{ owner(actor, a) and a.state != Frozen }}\n\
             action Pay(a: Account) {{ on Unauthorized on Ok }}\n\
             layer analysis refines product\n\
             refine resource Account {{\n  states {{ {states} }}\n  {maps}\n}}\n"
        )
    };
    let old = spec("Overdrawn", "map Overdrawn -> Active");
    let new = spec("Overdrawn, Dormant", "map Overdrawn -> Active\n  map Dormant -> Frozen");
    assert_not_breaking(&run_diff("map-new-state", &old, &new));
    // Re-mapping an existing state still changes what old rows mean.
    let remapped = spec("Overdrawn", "map Overdrawn -> Frozen");
    assert_breaking(
        &run_diff("map-remapped", &old, &remapped),
        &["[BREAKING_CHANGED_STATE_MAP] (Account.Overdrawn)", "[BREAKING_TIGHTENED_RULE] (FrozenEmpty)"],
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
    assert_breaking(
        &run,
        &[
            "[BREAKING_CHANGED_INITIAL_STATE] (R) Resource 'R' initial state changed from '<none>' to 'A'.",
            "[BREAKING_ADDED_RULE] (Big)",
            "[BREAKING_TIGHTENED_PERMISSION] (Pay)",
        ],
    );

    // Pure stateless -> stateful and stateful -> stateless resource transitions (even with no rules) are breaking.
    let pure_stateless = "resource Ticket { n : int }\n";
    let pure_stateful = "resource Ticket { states { Open, Closed } initial Open  n : int }\n";
    assert_breaking(
        &run_diff("pure-stateless-to-stateful", pure_stateless, pure_stateful),
        &["[BREAKING_CHANGED_INITIAL_STATE] (Ticket) Resource 'Ticket' initial state changed from '<none>' to 'Open'."],
    );
    assert_breaking(
        &run_diff("pure-stateful-to-stateless", pure_stateful, pure_stateless),
        &[
            "[BREAKING_REMOVED_STATE] (Ticket.Open)",
            "[BREAKING_CHANGED_INITIAL_STATE] (Ticket) Resource 'Ticket' initial state changed from 'Open' to '<none>'.",
        ],
    );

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
    // Adding a parent only grants access...
    let pay_by_ops = PAY_BY_STAFF.replace("Staff", "Ops");
    let (without_parent, with_parent) =
        (format!("{ACCT}group Ops\ngroup Manager\n{pay_by_ops}"), format!("{ACCT}group Ops\ngroup Manager in Ops\n{pay_by_ops}"));
    assert_not_breaking(&run_diff("group-parent-added", &without_parent, &with_parent));
    // ...except under the staff group, whose members the confused-deputy check exempts.
    let run = run_diff("group-parent-added-staff", &new, &old);
    assert_breaking(&run, &["[BREAKING_WEAKENED_CONFUSED_DEPUTY] (Manager)"]);
    assert!(!run.stdout.contains("PERMISSION"), "{}", run.stdout);
}

/// `Core.Leak` passes a `pii` field to `Analytics`; `membership` places the systems in groups.
fn pii_spec(groups: &str) -> String {
    format!(
        "{groups}\n\
         resource Account {{ states {{ Active }} iban : pii key }}\n\
         action Analytics.Track(iban: key) {{ on Ok }}\n\
         action Core.Leak(a: Account) {{ on Ok {{ call Analytics.Track(a.iban) }} }}\n"
    )
}

#[test]
fn joining_internal_system_is_a_privacy_regression() {
    // PII_EGRESS only covers systems outside `InternalSystem`: joining it switches the check off.
    let external = pii_spec("group InternalSystem\ngroup External\nsystem Core in InternalSystem\nsystem Analytics in External");
    let internal = pii_spec(
        "group InternalSystem\ngroup External\nsystem Core in InternalSystem\nsystem Analytics in External, InternalSystem",
    );
    let run = run_diff("pii-internal", &external, &internal);
    assert_breaking(&run, &["[BREAKING_WEAKENED_PII_EGRESS] (Analytics)"]);
    assert!(!run.stdout.contains("(Core)"), "Core was internal already:\n{}", run.stdout);
    // Without an `InternalSystem` group every system is external, so adding one is a regression
    // for the systems placed in it.
    let no_group = pii_spec("system Core\nsystem Analytics");
    let run = run_diff("pii-group-added", &no_group, &pii_spec("group InternalSystem\nsystem Core\nsystem Analytics in InternalSystem"));
    assert_breaking(&run, &["[BREAKING_WEAKENED_PII_EGRESS] (Analytics)"]);
    // Leaving the group is reported as a lost membership, not as a privacy regression.
    let run = run_diff("pii-internal-left", &internal, &external);
    assert!(!run.stdout.contains("PII"), "{}", run.stdout);
}

#[test]
fn removed_system_membership_is_breaking() {
    let old = format!("{ACCT}group Staff\nsystem Cron in Staff\n{PAY_BY_STAFF}");
    let left_group = format!("{ACCT}group Staff\nsystem Cron\n{PAY_BY_STAFF}");
    let run = run_diff("system-group", &old, &left_group);
    assert_breaking(&run, &["[BREAKING_REMOVED_SYSTEM_GROUP] (Cron)", "[BREAKING_TIGHTENED_PERMISSION] (Cron.Pay)"]);
    let removed = format!("{ACCT}group Staff\n{PAY_BY_STAFF}");
    let run = run_diff("system-removed", &old, &removed);
    // `action Pay` after `system Cron` is `Cron.Pay`; without the system it is a different
    // (unowned) action, so callers of `Cron.Pay` break.
    assert_breaking(&run, &["[BREAKING_REMOVED_SYSTEM] (Cron)", "[BREAKING_REMOVED_ACTION] (Cron.Pay)"]);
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

/// `x.state == Frozen` also matches `Overdrawn` (which maps to `Frozen`) only where the
/// comparison is written in a layer strictly above the one declaring `Overdrawn`. `rule_layer`
/// and `state_layer` place the rule and the refined state in `product` (top), `analysis` or
/// `engineering` (bottom).
fn layered_frozen_rule(rule_layer: &str, state_layer: &str) -> String {
    let mut src = String::new();
    for (layer, parent) in [("product", None), ("analysis", Some("product")), ("engineering", Some("analysis"))] {
        match parent {
            None => src.push_str(&format!("layer {layer}\n")),
            Some(parent) => src.push_str(&format!("layer {layer} refines {parent}\n")),
        }
        if layer == "product" {
            src.push_str("resource Account {\n    states { Active, Frozen }\n    initial Active\n    flagged : bool\n}\n");
        }
        if layer == state_layer {
            src.push_str("refine resource Account {\n    states { Overdrawn }\n    map Overdrawn -> Frozen\n}\n");
        }
        if layer == rule_layer {
            src.push_str("rule R { forall a: Account => a.state == Frozen -> a.flagged == true }\n");
        }
    }
    src
}

#[test]
fn moving_a_rule_or_a_child_state_across_layers_is_breaking() {
    // Same rule text, but moved above the layer of `Overdrawn`: it now also constrains
    // `Overdrawn` rows in the engineering view.
    let run = run_diff_in_layer(
        "rule-moved-up",
        "engineering",
        &layered_frozen_rule("engineering", "engineering"),
        &layered_frozen_rule("analysis", "engineering"),
    );
    assert_breaking(&run, &["[BREAKING_TIGHTENED_RULE] (R)"]);
    // Moving it down again only loosens.
    assert_not_breaking(&run_diff_in_layer(
        "rule-moved-down",
        "engineering",
        &layered_frozen_rule("analysis", "engineering"),
        &layered_frozen_rule("engineering", "engineering"),
    ));
    // Same for moving the child state below the rule's layer.
    let run = run_diff_in_layer(
        "state-moved-down",
        "engineering",
        &layered_frozen_rule("analysis", "analysis"),
        &layered_frozen_rule("analysis", "engineering"),
    );
    assert_breaking(&run, &["[BREAKING_TIGHTENED_RULE] (R)"]);
    assert_not_breaking(&run_diff_in_layer(
        "state-moved-up",
        "engineering",
        &layered_frozen_rule("analysis", "engineering"),
        &layered_frozen_rule("analysis", "analysis"),
    ));
}

#[test]
fn moving_a_permission_below_a_child_state_is_breaking() {
    // In `product` the permission admits `Overdrawn` accounts (a child of `Frozen` declared
    // below it); written in `analysis` next to `Overdrawn`, it no longer does.
    let spec = |product_perm: &str, analysis_perm: &str| {
        format!(
            "layer product\ngroup Staff\n\
             resource Account {{ states {{ Active, Frozen }} initial Active  balance : int }}\n\
             system Core\naction Core.Thaw(a: Account) {{ on Unauthorized on Ok }}\n{product_perm}\n\
             layer analysis refines product\n\
             refine resource Account {{\n    states {{ Overdrawn }}\n    map Overdrawn -> Frozen\n}}\n{analysis_perm}\n"
        )
    };
    let perm = "permission P on Core.Thaw(actor, a) { a.state == Frozen }";
    let run = run_diff_in_layer("perm-moved-down", "analysis", &spec(perm, ""), &spec("", perm));
    assert_breaking(&run, &["[BREAKING_TIGHTENED_PERMISSION] (Core.Thaw)"]);
    assert_not_breaking(&run_diff_in_layer("perm-moved-up", "analysis", &spec("", perm), &spec(perm, "")));
}

#[test]
fn http_route_changes_and_removals_are_breaking_including_refinements() {
    let old = "action Remove(id: key) http delete \"/v1/items/{id}\" { on Ok }\n\
               action Update(id: key) http PUT \"/v1/items/{id}\" { on Ok }\n";
    let new = "action Remove(id: key) { on Ok }\n\
               action Update(id: key) http PATCH \"/v1/items/{id}\" { on Ok }\n";
    let run = run_diff("http-route", old, new);
    assert_breaking(
        &run,
        &[
            "[BREAKING_REMOVED_HTTP_ROUTE] (Remove)",
            "[BREAKING_CHANGED_HTTP_ROUTE] (Update)",
        ],
    );

    // Adding an HTTP route or refining an unrouted action with `http` is non-breaking, while
    // changing a refined HTTP route in a leaf view is breaking.
    let layered = |leaf_http: &str| {
        format!(
            "layer base\naction Fetch(id: key) {{ on Ok }}\n\
             layer api refines base\nrefine action Fetch {leaf_http} {{ }}\n"
        )
    };
    assert_not_breaking(&run_diff("http-added", "action Fetch(id: key) { on Ok }\n", "action Fetch(id: key) http GET \"/v1/f/{id}\" { on Ok }\n"));
    let refined_change = run_diff(
        "http-refined-change",
        &layered("http GET \"/v1/fetch/{id}\""),
        &layered("http GET \"/v2/fetch/{id}\""),
    );
    assert_breaking(&refined_change, &["[BREAKING_CHANGED_HTTP_ROUTE] (Fetch)"]);
}

#[test]
fn outcome_subcodes_canonical_serialized_and_uninhabited_old_resources() {
    // Removing two distinct subcodes of the same category reports BOTH removals instead of deduplicating one away.
    let two_subcodes = "action Check(n: int) { on Ok on RuleViolation(\"MIN\") on RuleViolation(\"MAX\") }\n";
    let no_subcodes = "action Check(n: int) { on Ok }\n";
    let run = run_diff("subcodes-removed", two_subcodes, no_subcodes);
    assert_breaking(
        &run,
        &[
            "Outcome `on RuleViolation(\"MIN\")`",
            "Outcome `on RuleViolation(\"MAX\")`",
        ],
    );
    assert_eq!(run.stdout.matches("[BREAKING_REMOVED_OUTCOME] (Check)").count(), 2, "{}", run.stdout);

    // Bare `serialized` under `system Pay` and `action Pay.Charge() serialized` share canonical lock `"self:Pay.Charge"`.
    let sys_block = "system Pay\naction Charge(n: int) serialized { on Ok }\n";
    let qualified = "system Pay\naction Pay.Charge(n: int) serialized { on Ok }\n";
    assert_not_breaking(&run_diff("canonical-serialized", sys_block, qualified));

    // Contradictory universal rules on an unrelated/uninhabited old resource `Card` must NOT make
    // old hypotheses globally UNSAT and vacuously excuse a breaking rule on `Acct`!
    let old_with_empty_card = format!(
        "{ACCT}resource Card {{ limit : int }}\n\
         rule EmptyCard {{ forall c: Card => c.limit > 0 and c.limit < 0 }}\n\
         rule Pos {{ forall a: Acct => a.n >= 0 }}\n"
    );
    let new_tighter_acct = format!(
        "{ACCT}resource Card {{ limit : int }}\n\
         rule EmptyCard {{ forall c: Card => c.limit > 0 and c.limit < 0 }}\n\
         rule Pos {{ forall a: Acct => a.n >= 100 }}\n"
    );
    let run = run_diff("uninhabited-card", &old_with_empty_card, &new_tighter_acct);
    assert_breaking(&run, &["[BREAKING_TIGHTENED_RULE] (Pos)"]);
}
