//! `bspec-rs optimize` on the command line.

use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};

/// A flow over `n` same-typed rows that may alias: slow enough to verify (a few seconds in a
/// debug build) that verifying it twice shows. Nothing in it can be optimized.
fn aliasing_transfer_chain(n: usize) -> String {
    let params: Vec<String> = (0..n).map(|i| format!("p{i}: Account")).collect();
    let locks: Vec<String> = (0..n).map(|i| format!("p{i}")).collect();
    let mut body = String::new();
    for i in 0..n - 1 {
        if i != n / 2 {
            body.push_str(&format!("assume p{i}.balance >= 5\n"));
        }
        body.push_str(&format!("p{i}.balance = p{i}.balance - 5\np{}.balance = p{}.balance + 5\np{i}.note = p{}.note\n", i + 1, i + 1, i + 1));
    }
    format!(
        "resource Account {{ states {{ Active, Frozen }} initial Active balance : int note : int owner : ref Owner }}\n\
         resource Owner {{ states {{ Live }} initial Live limit : int }}\n\
         rule NonNeg {{ forall a: Account => a.balance >= 0 }}\n\
         rule Lim {{ forall a: Account => a.owner.limit >= a.note }}\n\
         action W({}) {{ on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
         on Ok {{ tx \"T\" locks({}) {{\n{body}}} }} }}\n",
        params.join(", "),
        locks.join(", ")
    )
}

fn timed_run(command: &str, spec: &PathBuf) -> (Duration, String) {
    let started = Instant::now();
    let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs")).arg(command).arg(spec).output().expect("failed to run bspec-rs");
    (started.elapsed(), String::from_utf8_lossy(&output.stdout).into_owned())
}

/// `optimize` verified the original and then the rewritten spec one after the other, even
/// when nothing was rewritten: twice as long as `check`. The original is now verified while
/// the rewrite is made (and an unchanged spec is not verified again).
#[test]
fn optimize_takes_about_as_long_as_one_check() {
    let dir = std::env::temp_dir().join(format!("bspec-optimize-cli-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("chain.bspec");
    std::fs::write(&spec, aliasing_transfer_chain(9)).unwrap();
    let (check_time, _) = timed_run("check", &spec);
    let (optimize_time, stdout) = timed_run("optimize", &spec);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(stdout.contains("0 change(s), findings 1 -> 1"), "{stdout}");
    assert!(
        optimize_time < check_time.mul_f64(1.5) + Duration::from_millis(300),
        "optimize {optimize_time:?} vs check {check_time:?}"
    );
}

#[test]
fn optimize_out_and_in_place_preserve_layers_and_pass_check() {
    let dir = std::env::temp_dir().join(format!("bspec-optimize-out-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src_path = dir.join("layered.bspec");
    let out_path = dir.join("optimized.bspec");

    let layered_src = r#"layer base
resource Account {
    states { Active }
    initial Active
    balance : int
}

layer ops refines base
refine resource Account {
    ext_key : key
}
action Lookup(k: key) {
    on NotFound
    on ConcurrencyConflict
    on ResourceUnavailable
    on Timeout
    on Ok {
        tx "t" locks(Account) {
            let acc = query Account by(ext_key == k)
            if true {
                acc.balance = acc.balance + 1
            }
        }
    }
}
"#;
    std::fs::write(&src_path, layered_src).unwrap();

    // `--out` writes optimized `.bspec` without mutating input file.
    let out = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args([
            "optimize",
            src_path.to_str().unwrap(),
            "--out",
            out_path.to_str().unwrap(),
        ])
        .output()
        .expect("run optimize --out");
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let rendered = std::fs::read_to_string(&out_path).unwrap();
    assert!(rendered.contains("layer ops refines base"), "{rendered}");
    assert!(rendered.contains("index (ext_key)"), "missing auto-added index on refine resource:\n{rendered}");
    assert!(!rendered.contains("if true"), "constant if inside tx should be folded:\n{rendered}");

    // And the written file checks cleanly with 0 findings!
    let check = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("check")
        .arg(&out_path)
        .output()
        .expect("run check");
    assert_eq!(check.status.code(), Some(0), "{}{}", String::from_utf8_lossy(&check.stdout), String::from_utf8_lossy(&check.stderr));

    // `--in-place` rewrites a single input file directly.
    let inplace = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args(["optimize", "--in-place", src_path.to_str().unwrap()])
        .output()
        .expect("run optimize --in-place");
    assert_eq!(inplace.status.code(), Some(0), "{}", String::from_utf8_lossy(&inplace.stderr));
    let updated = std::fs::read_to_string(&src_path).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(updated.contains("index (ext_key)"), "{updated}");
}
