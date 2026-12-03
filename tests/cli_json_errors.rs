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

/// Writing diagnostics to a full or closed stderr used to panic (exit 101) before the JSON
/// report reached stdout.
#[test]
fn unwritable_stderr_does_not_lose_the_report() {
    let Ok(full) = std::fs::OpenOptions::new().write(true).open("/dev/full") else {
        return; // not Linux
    };
    let dir = std::env::temp_dir().join(format!("bspec-cli-stderr-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("bad.bspec");
    std::fs::write(&spec, "resource A { states { X } }\naction F(a: Nope) { on Ok }\n").unwrap();
    for args in [&["--json", spec.to_str().unwrap()][..], &["--json", "--bogus"][..]] {
        let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
            .arg("check")
            .args(args)
            .stderr(full.try_clone().unwrap())
            .output()
            .expect("run bspec-rs");
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), Some(2), "{:?}: {}", args, stdout);
        assert!(stdout.contains("\"errors\":["), "{:?}: {}", args, stdout);
    }
    let _ = std::fs::remove_dir_all(&dir);
}
