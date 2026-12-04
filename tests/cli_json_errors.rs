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

#[test]
fn compile_layer_uses_target_layer_subsystem_and_frontend_rejects_duplicates_and_ctrl_chars() {
    let dir = std::env::temp_dir().join(format!("bspec-cli-compile-pkg-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("multi_sub.bspec");
    let out_dir = dir.join("zig_out");

    let multi_sub = r#"subsystem CoreBase
layer base
resource Item {
    states { Open }
    initial Open
}

subsystem AlphaSvc
layer alpha refines base

subsystem BillingSvc
layer billing refines base
action Ping() {
    on ResourceUnavailable
    on Timeout
    on Ok
}
"#;
    std::fs::write(&spec_path, multi_sub).unwrap();
    let compile = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args([
            "compile",
            "--layer",
            "billing",
            "--out",
            out_dir.to_str().unwrap(),
            spec_path.to_str().unwrap(),
        ])
        .output()
        .expect("run compile");
    let stdout = String::from_utf8_lossy(&compile.stdout);
    assert_eq!(compile.status.code(), Some(0), "{stdout}{}", String::from_utf8_lossy(&compile.stderr));
    assert!(stdout.contains("pkg=billingsvc"), "expected target layer subsystem pkg:\n{stdout}");

    // Control characters (`\r`, `\0`, `\t`) inside `"..."` string literals are rejected by the lexer.
    for (idx, bad_str) in [
        "action A() serialized(\"lock\rname\") { on Ok }\n",
        "action A() serialized(\"lock\0name\") { on Ok }\n",
        "action A() serialized(\"lock\tname\") { on Ok }\n",
    ]
    .iter()
    .enumerate()
    {
        let bad_path = dir.join(format!("bad_{idx}.bspec"));
        std::fs::write(&bad_path, bad_str).unwrap();
        let res = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
            .args(["check", bad_path.to_str().unwrap()])
            .output()
            .unwrap();
        assert_eq!(res.status.code(), Some(2), "case {idx} must be rejected");
        assert!(
            String::from_utf8_lossy(&res.stderr).contains("control character"),
            "case {idx}: {}",
            String::from_utf8_lossy(&res.stderr)
        );
    }

    // Duplicate `timeout`, `serialized`, `idempotent`, `retries`, and `initial` clauses are rejected.
    for (idx, dup_src) in [
        "action A() timeout 1s timeout 2s { on Ok }\n",
        "action A() serialized serialized(\"k\") { on Ok }\n",
        "action A() idempotent idempotent { on DuplicateRequest on Ok }\n",
        "idempotent action A() idempotent { on DuplicateRequest on Ok }\n",
        "action B() { on Ok }\naction A() { on Ok { call B() retries 1 retries 2 } }\n",
        "resource R { states { A, B } initial A initial B }\n",
    ]
    .iter()
    .enumerate()
    {
        let dup_path = dir.join(format!("dup_{idx}.bspec"));
        std::fs::write(&dup_path, dup_src).unwrap();
        let res = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
            .args(["check", dup_path.to_str().unwrap()])
            .output()
            .unwrap();
        assert_eq!(res.status.code(), Some(2), "dup case {idx} must fail parse: {dup_src}");
        assert!(
            String::from_utf8_lossy(&res.stderr).contains("duplicate '"),
            "dup case {idx}: {}",
            String::from_utf8_lossy(&res.stderr)
        );
    }

    // `resource string` / `system string` / `group string` cannot shadow built-in `string` (`ValueType::Key`).
    for decl in [
        "resource string { states { A } initial A }\n",
        "system string\n",
        "group string\n",
    ] {
        let str_path = dir.join("builtin_string.bspec");
        std::fs::write(&str_path, decl).unwrap();
        let res = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
            .args(["check", str_path.to_str().unwrap()])
            .output()
            .unwrap();
        assert_eq!(res.status.code(), Some(2), "{decl}");
        assert!(String::from_utf8_lossy(&res.stderr).contains("built-in name"), "{}", String::from_utf8_lossy(&res.stderr));
    }

    // `initial` state on base resource referencing a state declared only in a child layer fails `--layer child`.
    let init_below = dir.join("init_below.bspec");
    std::fs::write(
        &init_below,
        "layer base\nresource Order { states { Open } initial Settled }\n\
         layer child refines base\nrefine resource Order { states { Settled } map Settled -> Open }\n",
    )
    .unwrap();
    let res_init = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args(["check", "--layer", "child", init_below.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(res_init.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&res_init.stderr).contains("only a lower layer declares it"),
        "{}",
        String::from_utf8_lossy(&res_init.stderr)
    );

    // `check --layer clean_leaf` ignores a broken sibling leaf's `delegate` block.
    let sib_del = dir.join("sib_delegate.bspec");
    std::fs::write(
        &sib_del,
        "layer base\nresource Order { states { Open } initial Open }\n\
         action Ship(o: Order) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
         layer clean_leaf refines base\n\
         layer broken_leaf refines base\ndelegate to nonexistent { action Ship { InvalidState } }\n\
         delegate to base { action Ship { InvalidState } }\n",
    )
    .unwrap();
    let res_clean = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args(["check", "--layer", "clean_leaf", sib_del.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(res_clean.status.code(), Some(0), "{}", String::from_utf8_lossy(&res_clean.stderr));

    let _ = std::fs::remove_dir_all(&dir);
}
