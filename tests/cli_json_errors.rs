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
        // `--json` used to be taken as the layer name.
        &["--layer", "--json"][..],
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

/// `--` ends the options, so a file whose name starts with `-` can be checked; after it,
/// `--json` is a path, not the JSON flag.
#[test]
fn double_dash_ends_options() {
    let dir = std::env::temp_dir().join(format!("bspec-cli-dashdash-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("-dash.bspec"), "resource A { states { X } }\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .current_dir(&dir)
        .args(["check", "--", "-dash.bspec"])
        .output()
        .expect("run bspec-rs");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert_eq!(output.status.code(), Some(0), "{stdout}{}", String::from_utf8_lossy(&output.stderr));
    assert!(stdout.contains("OK: -dash.bspec verified cleanly"), "{stdout}");
    let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .current_dir(&dir)
        .args(["check", "--", "--json"])
        .output()
        .expect("run bspec-rs");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty(), "no JSON report: --json after -- is a file name");
}

#[test]
fn optimize_and_load_report_missing_files_and_unwritable_stdout_exits_2() {
    for subcmd in ["optimize", "load"] {
        let out = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
            .arg(subcmd)
            .output()
            .expect("run bspec-rs");
        assert_eq!(out.status.code(), Some(2), "{subcmd} without files should exit 2");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("error: no .bspec files given"), "{subcmd}: {stderr}");
    }

    if let Ok(full) = std::fs::OpenOptions::new().write(true).open("/dev/full") {
        let dir = std::env::temp_dir().join(format!("bspec-cli-stdout-full-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let spec = dir.join("ok.bspec");
        std::fs::write(&spec, "resource A { states { X } initial X }\n").unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
            .args(["check", spec.to_str().unwrap()])
            .stdout(full)
            .output()
            .expect("run check > /dev/full");
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(out.status.code(), Some(2), "stdout ENOSPC must exit 2");
    }
}
