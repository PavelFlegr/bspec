//! `check --json` promises a JSON report on stdout even when the command cannot run.

use std::process::Command;

fn check_stdout(args: &[&str]) -> (Option<i32>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("check")
        .args(args)
        .output()
        .expect("run bspec-rs");
    (output.status.code(), String::from_utf8(output.stdout).expect("stdout is UTF-8"))
}

#[test]
fn json_usage_errors_are_reported_on_stdout() {
    for args in [
        &["--json", "--scope", "9", "x.bspec"][..],
        &["--scope", "9", "--json", "x.bspec"][..], // the error stops parsing before --json
        &["--json", "--bogus", "x.bspec"][..],
        &["--json", "--layer"][..],
        &["--json"][..],
    ] {
        let (code, stdout) = check_stdout(args);
        assert_eq!(code, Some(2), "{:?}", args);
        let line = stdout.trim();
        assert!(line.starts_with("{\"file\":\"\",\"layer\":null,\"scope\":3,\"errors\":[\"error: "), "{:?}: {:?}", args, stdout);
        assert!(line.ends_with("],\"findings\":[],\"finding_count\":0}"), "{:?}: {:?}", args, stdout);
    }
}

#[test]
fn usage_errors_without_json_keep_stdout_empty() {
    let (code, stdout) = check_stdout(&["--scope", "9", "x.bspec"]);
    assert_eq!(code, Some(2));
    assert!(stdout.is_empty(), "{:?}", stdout);
}
