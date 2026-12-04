//! Regression suite: runs `bspec-rs check` on every `tests/specs/**/*.bspec`
//! and compares the outcome with `// expect:` directives in the file header.
//!
//! Directives (one per line, anywhere in the file):
//!   // args: --layer product          extra CLI args before the file path
//!   // expect: ok                      exit 0 and "verified cleanly"
//!   // expect: finding KIND            stdout contains "[KIND]"
//!   // expect: no-finding KIND         stdout does not contain "[KIND]"
//!   // expect: output SUBSTRING        stdout contains SUBSTRING (e.g. which rule a finding names)
//!   // expect: error SUBSTRING         exit 2 (error), stderr contains SUBSTRING
//! Every run must finish within the timeout and must not panic or die by signal.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const TIMEOUT: Duration = Duration::from_secs(20);

fn collect_specs(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_specs(&path, out);
        } else if path.extension().is_some_and(|e| e == "bspec") {
            out.push(path);
        }
    }
}

struct RunResult {
    exit_code: Option<i32>,
    stdout: String,
    stderr: String,
}

fn run_check(args: &[String], spec: &Path) -> Result<RunResult, String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("check")
        .args(args)
        .arg(spec)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn failed: {e}"))?;
    // Drain both pipes while the child runs: a child whose output exceeds the pipe buffer
    // would otherwise block on write and be misreported as a timeout.
    let stdout_reader = drain_in_background(child.stdout.take());
    let stderr_reader = drain_in_background(child.stderr.take());
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            break status;
        }
        if started.elapsed() > TIMEOUT {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("timed out after {TIMEOUT:?}"));
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    Ok(RunResult {
        exit_code: status.code(),
        stdout: stdout_reader.join().unwrap_or_default(),
        stderr: stderr_reader.join().unwrap_or_default(),
    })
}

fn drain_in_background<R: std::io::Read + Send + 'static>(
    pipe: Option<R>,
) -> std::thread::JoinHandle<String> {
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        if let Some(mut pipe) = pipe {
            let _ = pipe.read_to_end(&mut bytes);
        }
        String::from_utf8_lossy(&bytes).into_owned()
    })
}

fn check_spec(spec: &Path) -> Result<(), String> {
    let text = std::fs::read_to_string(spec).map_err(|e| e.to_string())?;
    let mut args = Vec::new();
    let mut expectations = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("// args:") {
            args.extend(rest.split_whitespace().map(str::to_string));
        } else if let Some(rest) = line.strip_prefix("// expect:") {
            expectations.push(rest.trim().to_string());
        }
    }
    if expectations.is_empty() {
        return Err("no `// expect:` directive".into());
    }

    let run = run_check(&args, spec)?;
    let Some(code) = run.exit_code else {
        return Err(format!("killed by signal\nstderr:\n{}", run.stderr));
    };
    if code == 101 || run.stderr.contains("panicked") {
        return Err(format!("panicked\nstderr:\n{}", run.stderr));
    }

    let context = || format!("exit={code}\nstdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    for expectation in &expectations {
        let (verb, arg) = expectation.split_once(' ').unwrap_or((expectation.as_str(), ""));
        let arg = arg.trim();
        let ok = match verb {
            "ok" => code == 0 && run.stdout.contains("verified cleanly"),
            "finding" => run.stdout.contains(&format!("[{arg}]")),
            "no-finding" => !run.stdout.contains(&format!("[{arg}]")),
            "output" => run.stdout.contains(arg),
            "error" => code == 2 && run.stderr.contains(arg),
            other => return Err(format!("unknown directive verb '{other}'")),
        };
        if !ok {
            return Err(format!("expectation `{expectation}` failed\n{}", context()));
        }
    }
    Ok(())
}

#[test]
fn spec_regressions() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs");
    let mut specs = Vec::new();
    collect_specs(&root, &mut specs);
    specs.sort();

    let failures: Vec<String> = specs
        .iter()
        .filter_map(|spec| check_spec(spec).err().map(|e| format!("{}: {e}", spec.display())))
        .collect();
    if !failures.is_empty() {
        panic!("{} of {} specs failed:\n\n{}", failures.len(), specs.len(), failures.join("\n\n"));
    }
}

/// The shipped examples must keep producing exactly the findings their header comments promise.
#[test]
fn shipped_examples() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let examples = root.join("layered");
    let cases: &[(&str, &[&str])] = &[
        ("product.bspec", &[]),
        ("engineering.bspec", &[]),
        ("broken_advanced.bspec", &["UNCOMPENSATED_PARTIAL_FAILURE", "DEAD_BRANCH", "CONFUSED_DEPUTY", "PII_EGRESS"]),
        ("broken_concurrency.bspec", &["UNPROTECTED_MUTATION", "CROSS_SYSTEM_TX", "NON_IDEMPOTENT_MUTATION", "CONCURRENT_WRITE_RACE"]),
        ("broken_indexes.bspec", &["UNINDEXED_QUERY", "PARTIAL_INDEX_SCAN"]),
        ("broken_ops.bspec", &["TIMEOUT_BUDGET_EXCEEDED", "RETRY_AMPLIFICATION", "N_PLUS_ONE_LOOP"]),
        ("broken_reliability.bspec", &["DUAL_WRITE_HAZARD", "DANGLING_REFERENCE", "LOCK_ORDER_DEADLOCK", "UNHANDLED_CALLEE_FAULT"]),
        ("broken_verification.bspec", &["INVARIANT_VIOLATION", "TOCTOU_INTERLEAVING_BUG", "LIVENESS_VIOLATION"]),
    ];
    let mut failures = Vec::new();
    for (file, kinds) in cases {
        let run = match run_check(&[], &examples.join(file)) {
            Ok(run) => run,
            Err(e) => {
                failures.push(format!("{file}: {e}"));
                continue;
            }
        };
        let clean = run.exit_code == Some(0) && run.stdout.contains("verified cleanly");
        if kinds.is_empty() && !clean {
            failures.push(format!("{file}: expected clean\n{}{}", run.stdout, run.stderr));
        }
        for kind in *kinds {
            if !run.stdout.contains(&format!("[{kind}]")) {
                failures.push(format!("{file}: missing [{kind}]\n{}{}", run.stdout, run.stderr));
            }
        }
    }

    // Standalone end-to-end FX payments app must verify cleanly.
    match run_check(&[], &root.join("fx_payments_app.bspec")) {
        Ok(run) if run.exit_code == Some(0) && run.stdout.contains("verified cleanly") => {}
        Ok(run) => failures.push(format!("fx_payments_app.bspec: expected clean\n{}{}", run.stdout, run.stderr)),
        Err(e) => failures.push(format!("fx_payments_app.bspec: {e}")),
    }

    // Broken delegation example must fail layer resolution (exit 2) with both refinement errors.
    match run_check(&[], &examples.join("broken_delegation.bspec")) {
        Ok(run) => {
            if run.exit_code != Some(2)
                || !run.stderr.contains("UNHANDLED_DELEGATION")
                || !run.stderr.contains("UNMAPPED_REFINEMENT_STATE")
            {
                failures.push(format!(
                    "broken_delegation.bspec: expected exit 2 with UNHANDLED_DELEGATION and UNMAPPED_REFINEMENT_STATE\nexit={:?}\n{}{}",
                    run.exit_code, run.stdout, run.stderr
                ));
            }
        }
        Err(e) => failures.push(format!("broken_delegation.bspec: {e}")),
    }

    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
