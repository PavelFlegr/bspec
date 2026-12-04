//! Tests of the z3 backend. The SMT-LIB text tests always run; the differential tests run
//! only where z3 is found (`locate_z3`) and pass trivially elsewhere.
//!
//! The differential test asks both backends the same random queries (the generators of the
//! solver's fuzzing harness) and fails on any SAT/UNSAT disagreement where neither side gave
//! up: one of the two solvers is then wrong. `BSPEC_Z3_DIFF_CASES` sets how many queries per
//! generator (default 30; the
//! debug build's built-in solver is slow on the larger ones).

use super::super::{BoolExpr, LinExpr, SatResult, Solver, MAX_SEARCH_WORK, BACKEND_TEST_LOCK};
use super::{check_sat_with, holds, is_selected, locate_z3, process::paren_balance, select_backend, smtlib, Z3_PATH_ENV};

fn int(c: i64) -> LinExpr {
    LinExpr::constant(c)
}

/// A linear expression `sum(k * x_v) + c` built term by term (so huge coefficients overflow
/// exactly as in the verifier).
fn lin(terms: &[(usize, i64)], c: i64) -> LinExpr {
    terms.iter().fold(int(c), |e, &(v, k)| e.add(&LinExpr::var(v).scale(k)))
}

#[test]
fn smtlib_writes_exact_negative_and_extreme_constants() {
    let atoms = [
        BoolExpr::LeZero(lin(&[(0, 1)], i64::MIN)),
        BoolExpr::LeZero(lin(&[(0, -3), (2, i64::MAX)], 7)),
        BoolExpr::Not(Box::new(BoolExpr::LeZero(lin(&[(1, 1)], i64::MIN)))),
        BoolExpr::And(Vec::new()),
        BoolExpr::Or(vec![BoolExpr::Var(1), BoolExpr::LeZero(int(-1))]),
    ];
    let query = smtlib::Query::new(2, 3, &atoms).unwrap();
    let script = query.script();
    assert!(script.contains("(assert (<= i0 9223372036854775808))"), "{script}");
    assert!(script.contains("(assert (<= (+ (* (- 3) i0) (* 9223372036854775807 i2)) (- 7)))"), "{script}");
    assert!(script.contains("(assert (not (<= i1 9223372036854775808)))"), "{script}");
    assert!(script.contains("(assert true)") && script.contains("(assert (or b1 true))"), "{script}");
    assert!(script.contains("(declare-const b1 Bool)") && !script.contains("b0 Bool"), "{script}");
}

#[test]
fn smtlib_parses_models_and_rejects_values_outside_i64() {
    let atoms = [BoolExpr::Var(0), BoolExpr::LeZero(lin(&[(0, 1), (1, 1)], 0))];
    let query = smtlib::Query::new(1, 2, &atoms).unwrap();
    let model = query.parse_model("((b0 true)\n (i0 (- 9223372036854775808))\n (i1 42))").unwrap();
    assert_eq!((model.bools, model.ints), (vec![true], vec![i64::MIN, 42]));
    assert!(query.parse_model("((b0 true) (i0 9223372036854775808) (i1 0))").is_none());
    assert!(query.parse_model("((b0 maybe))").is_none());
}

#[test]
fn overflowed_expressions_are_not_sent() {
    let overflowed = BoolExpr::LeZero(lin(&[(0, i64::MAX)], 0).add(&lin(&[(0, i64::MAX)], 0)));
    assert!(smtlib::Query::new(0, 1, &[overflowed]).is_none());
}

/// Sends `assertions` to z3 (if found) and returns its answer.
fn z3_answer(binary: &std::path::Path, bools: usize, ints: usize, assertions: &[BoolExpr]) -> SatResult {
    check_sat_with(binary, &solver_with(bools, ints, assertions), MAX_SEARCH_WORK)
}

fn solver_with(bools: usize, ints: usize, assertions: &[BoolExpr]) -> Solver {
    let mut s = Solver::new();
    for _ in 0..bools {
        s.fresh_bool();
    }
    for _ in 0..ints {
        s.fresh_int();
    }
    assertions.iter().for_each(|a| s.assert(a.clone()));
    s
}

#[test]
fn z3_decides_coefficients_near_the_i64_limits() {
    let Ok(binary) = locate_z3() else { return };
    // 2^62 * x == 2^62 + 2^62 - 2^62  with x in 0..=3: SAT only with x == 1.
    let big = 1i64 << 62;
    let atoms = [
        BoolExpr::eq_lin(&lin(&[(0, big)], 0), &int(big)),
        BoolExpr::ge(&LinExpr::var(0), &int(0)),
        BoolExpr::le(&LinExpr::var(0), &int(3)),
    ];
    let SatResult::Sat(model) = z3_answer(&binary, 0, 1, &atoms) else { panic!("expected SAT") };
    assert_eq!(model.ints, vec![1]);
    // x <= 2^63 (the atom keeps i64::MIN as its constant), x <= i64::MAX, x >= i64::MAX - 1.
    let atoms = [
        BoolExpr::LeZero(lin(&[(0, 1)], i64::MIN)),
        BoolExpr::le(&LinExpr::var(0), &int(i64::MAX)),
        BoolExpr::ge(&LinExpr::var(0), &int(i64::MAX - 1)),
    ];
    let SatResult::Sat(model) = z3_answer(&binary, 0, 1, &atoms) else { panic!("expected SAT") };
    assert!(model.ints[0] >= i64::MAX - 1, "{model:?}");
    // A model outside i64 is Unknown, like the built-in solver's.
    let beyond = [BoolExpr::Not(Box::new(BoolExpr::LeZero(lin(&[(0, 1)], i64::MIN))))];
    assert!(matches!(z3_answer(&binary, 0, 1, &beyond), SatResult::Unknown));
}

#[test]
fn z3_queries_are_cancelled_promptly() {
    use crate::smt::cancellation::run_cancellable;
    use std::sync::atomic::AtomicBool;
    use std::sync::Arc;
    use std::time::{Duration, Instant};
    let Ok(binary) = locate_z3() else { return };
    // 13 pigeons in 12 holes: far beyond 20 ms for z3 too.
    let holes = 12;
    let mut assertions = Vec::new();
    let sits = |p: usize, h: usize| BoolExpr::Var(p * holes + h);
    for p in 0..=holes {
        assertions.push(BoolExpr::or((0..holes).map(|h| sits(p, h)).collect()));
    }
    for h in 0..holes {
        for a in 0..=holes {
            for b in a + 1..=holes {
                assertions.push(BoolExpr::or(vec![BoolExpr::not(sits(a, h)), BoolExpr::not(sits(b, h))]));
            }
        }
    }
    let started = Instant::now();
    let (answer, gave_up) = run_cancellable(started + Duration::from_millis(20), Arc::new(AtomicBool::new(false)), || {
        z3_answer(&binary, (holes + 1) * holes, 0, &assertions)
    });
    assert!(matches!(answer, SatResult::Unknown) && gave_up);
    assert!(started.elapsed() < Duration::from_millis(1000), "{:?}", started.elapsed());
    // The killed process is replaced for the next query.
    assert!(matches!(z3_answer(&binary, 1, 0, &[BoolExpr::Var(0)]), SatResult::Sat(_)));
}

/* ---- differential test over the fuzzing harness's generators ---- */

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// Uniform in `lo..=hi`.
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i64
    }

    fn one_in(&mut self, n: u64) -> bool {
        self.next() % n == 0
    }
}

/// A generated query: boolean and integer variable counts and the assertions.
struct Case {
    bools: usize,
    ints: usize,
    assertions: Vec<BoolExpr>,
}

fn le(terms: Vec<(usize, i64)>, c: i64) -> BoolExpr {
    BoolExpr::LeZero(lin(&terms, c))
}

fn eq(terms: Vec<(usize, i64)>, c: i64) -> BoolExpr {
    let negated: Vec<(usize, i64)> = terms.iter().map(|&(v, k)| (v, -k)).collect();
    BoolExpr::And(vec![le(terms, c), le(negated, -c)])
}

fn neq(terms: Vec<(usize, i64)>, c: i64) -> BoolExpr {
    BoolExpr::Not(Box::new(eq(terms, c)))
}

fn not(e: BoolExpr) -> BoolExpr {
    BoolExpr::Not(Box::new(e))
}

/// `-bound <= x_i <= bound` for every integer.
fn boxed(ints: usize, bound: i64) -> Vec<BoolExpr> {
    (0..ints).flat_map(|i| [le(vec![(i, 1)], -bound), le(vec![(i, -1)], -bound)]).collect()
}

fn coefficient(r: &mut Rng, max: i64, big: bool) -> i64 {
    if big && r.one_in(6) {
        let extremes = [1i64 << 40, -(1i64 << 40), 1 << 50, 3037000499, -3037000499, (1 << 61) - 1, 1 << 31, 999_999_937];
        return extremes[r.range(0, extremes.len() as i64 - 1) as usize];
    }
    loop {
        let k = r.range(-max, max);
        if k != 0 {
            return k;
        }
    }
}

fn random_atom(r: &mut Rng, bools: usize, ints: usize, max_coeff: i64, max_const: i64, big: bool) -> BoolExpr {
    if bools > 0 && (ints == 0 || r.one_in(2)) {
        let b = BoolExpr::Var(r.range(0, bools as i64 - 1) as usize);
        return if r.one_in(2) { not(b) } else { b };
    }
    let mut terms: Vec<(usize, i64)> = (0..ints).filter(|_| r.range(0, 2) > 0).map(|v| (v, 0)).collect();
    terms.iter_mut().for_each(|t| t.1 = coefficient(r, max_coeff, big));
    if terms.is_empty() {
        terms.push((r.range(0, ints as i64 - 1) as usize, 1));
    }
    let c = r.range(-max_const, max_const);
    match r.range(0, 5) {
        0..=2 => le(terms, c),
        3 => eq(terms, c),
        4 => neq(terms, c),
        _ => not(le(terms, c)),
    }
}

/// Random clause soup near the SAT/UNSAT threshold.
fn soup(r: &mut Rng) -> Case {
    let (bools, ints, bound, big) = (r.range(0, 7) as usize, r.range(1, 3) as usize, r.range(1, 3), r.one_in(4));
    let mut assertions = boxed(ints, bound);
    for _ in 0..r.range(3, 6 + 4 * (bools + ints) as i64) {
        let width = r.range(1, 4);
        assertions.push(BoolExpr::Or((0..width).map(|_| random_atom(r, bools, ints, 3, 4, big)).collect()));
    }
    Case { bools, ints, assertions }
}

/// Integer pigeonhole: `k` pairwise distinct integers in `0..holes`, some disequalities
/// dropped or routed through boolean ordering variables, plus noise.
fn pigeons(r: &mut Rng) -> Case {
    let holes = r.range(2, 4) as usize;
    let ints = holes + r.range(0, 1) as usize;
    let bools = r.range(0, 4) as usize;
    let mut assertions = boxed(ints, holes as i64);
    for i in 0..ints {
        assertions.push(le(vec![(i, -1)], 0));
        assertions.push(le(vec![(i, 1)], -(holes as i64 - 1)));
    }
    for i in 0..ints {
        for j in i + 1..ints {
            if r.one_in(7) {
                continue;
            }
            match r.range(0, 2) {
                0 => assertions.push(neq(vec![(i, 1), (j, -1)], 0)),
                1 => assertions.push(BoolExpr::Or(vec![le(vec![(i, 1), (j, -1)], 1), le(vec![(j, 1), (i, -1)], 1)])),
                _ if bools > 0 => {
                    let b = BoolExpr::Var(r.range(0, bools as i64 - 1) as usize);
                    assertions.push(BoolExpr::Or(vec![not(b.clone()), le(vec![(i, 1), (j, -1)], 1)]));
                    assertions.push(BoolExpr::Or(vec![b, le(vec![(j, 1), (i, -1)], 1)]));
                }
                _ => assertions.push(neq(vec![(i, 1), (j, -1)], 0)),
            }
        }
    }
    for _ in 0..r.range(0, 5) {
        let width = r.range(1, 3);
        assertions.push(BoolExpr::Or((0..width).map(|_| random_atom(r, bools, ints, 2, 3, false)).collect()));
    }
    if r.one_in(3) {
        let all: Vec<(usize, i64)> = (0..ints).map(|i| (i, 1)).collect();
        let total = r.range(0, (ints * (holes - 1)) as i64);
        assertions.push(if r.one_in(2) { eq(all, -total) } else { le(all, -total) });
    }
    Case { bools, ints, assertions }
}

/// Boolean pigeonhole core with integer side conditions behind implications.
fn boolean_pigeons(r: &mut Rng) -> Case {
    let holes = r.range(2, 3) as usize;
    let pigeons = holes + r.range(0, 1) as usize;
    let bools = (pigeons * holes).min(12);
    let (ints, bound) = (r.range(1, 2) as usize, r.range(1, 2));
    let mut assertions = boxed(ints, bound);
    let sits = |p: usize, h: usize| p * holes + h;
    for p in 0..pigeons {
        assertions.push(BoolExpr::Or((0..holes).filter(|&h| sits(p, h) < bools).map(|h| BoolExpr::Var(sits(p, h))).collect()));
    }
    for h in 0..holes {
        for a in 0..pigeons {
            for b in a + 1..pigeons {
                if sits(a, h) < bools && sits(b, h) < bools {
                    assertions.push(BoolExpr::Or(vec![not(BoolExpr::Var(sits(a, h))), not(BoolExpr::Var(sits(b, h)))]));
                }
            }
        }
    }
    for _ in 0..r.range(1, 6) {
        let b = r.range(0, bools as i64 - 1) as usize;
        let big = r.one_in(5);
        let atom = random_atom(r, 0, ints, 3, 3, big);
        assertions.push(BoolExpr::Or(vec![not(BoolExpr::Var(b)), atom]));
    }
    Case { bools, ints, assertions }
}

/// Tight equality systems (parity) with disjunctions.
fn equalities(r: &mut Rng) -> Case {
    let (bools, ints, bound, big) = (r.range(0, 3) as usize, r.range(2, 4) as usize, r.range(1, 3), r.one_in(3));
    let mut assertions = boxed(ints, bound);
    for _ in 0..r.range(1, 3) {
        let terms: Vec<(usize, i64)> = (0..ints).filter(|_| r.one_in(2)).collect::<Vec<_>>().into_iter().map(|v| (v, coefficient(r, 5, big))).collect();
        if terms.is_empty() {
            continue;
        }
        let c = r.range(-6, 6);
        if bools > 0 && r.one_in(2) {
            assertions.push(BoolExpr::Or(vec![BoolExpr::Var(r.range(0, bools as i64 - 1) as usize), eq(terms, c)]));
        } else {
            assertions.push(eq(terms, c));
        }
    }
    for _ in 0..r.range(1, 6) {
        let width = r.range(1, 3);
        assertions.push(BoolExpr::Or((0..width).map(|_| random_atom(r, bools, ints, 4, 6, big)).collect()));
    }
    Case { bools, ints, assertions }
}

/// Larger 3-SAT-like clause sets over bools and ints with a planted solution (always SAT).
fn planted(r: &mut Rng) -> Case {
    let (bools, ints, bound, big) = (r.range(8, 40) as usize, r.range(1, 5) as usize, r.range(2, 6), r.one_in(5));
    let hidden_bools: Vec<bool> = (0..bools).map(|_| r.one_in(2)).collect();
    let hidden_ints: Vec<i64> = (0..ints).map(|_| r.range(-bound, bound)).collect();
    let hidden = super::super::Model { bools: hidden_bools, ints: hidden_ints };
    let mut assertions = boxed(ints, bound);
    let ratio = 3.6 + r.range(0, 10) as f64 * 0.1;
    for _ in 0..((bools + 2 * ints) as f64 * ratio) as usize {
        let width = if r.one_in(5) { 2 } else { 3 };
        let mut literals: Vec<BoolExpr> = (0..width)
            .map(|_| {
                let atom_ints = if r.one_in(3) { ints } else { 0 };
                random_atom(r, bools, atom_ints, 4, 6, big)
            })
            .collect();
        if !literals.iter().any(|l| holds(l, &hidden)) {
            let i = r.range(0, width - 1) as usize;
            literals[i] = not(literals[i].clone());
        }
        assertions.push(BoolExpr::Or(literals));
    }
    Case { bools, ints, assertions }
}

#[test]
fn z3_and_builtin_agree_on_fuzzing_harness_queries() {
    let Ok(binary) = locate_z3() else { return };
    let per_generator: u64 = std::env::var("BSPEC_Z3_DIFF_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(30);
    let first_seed: u64 = std::env::var("BSPEC_Z3_DIFF_SEED").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
    let generators: [(&str, fn(&mut Rng) -> Case); 5] =
        [("soup", soup), ("pigeons", pigeons), ("boolean_pigeons", boolean_pigeons), ("equalities", equalities), ("planted", planted)];
    let mut disagreements = Vec::new();
    for (name, generate) in generators {
        let (mut sat, mut unsat, mut builtin_unknown, mut z3_unknown) = (0, 0, 0, 0);
        let (mut builtin_time, mut z3_time) = (std::time::Duration::ZERO, std::time::Duration::ZERO);
        for seed in first_seed..first_seed + per_generator {
            let case = generate(&mut Rng::new(seed));
            let solver = solver_with(case.bools, case.ints, &case.assertions);
            let started = std::time::Instant::now();
            let builtin = solver.check_sat();
            builtin_time += started.elapsed();
            let started = std::time::Instant::now();
            let z3 = check_sat_with(&binary, &solver, MAX_SEARCH_WORK);
            z3_time += started.elapsed();
            for (backend, answer) in [("builtin", &builtin), ("z3", &z3)] {
                if let SatResult::Sat(model) = answer {
                    if !case.assertions.iter().all(|a| holds(a, model)) {
                        disagreements.push(format!("{name} seed {seed}: bad {backend} model {model:?}\n{:?}", case.assertions));
                    }
                }
            }
            match (&builtin, &z3) {
                (SatResult::Sat(_), SatResult::Sat(_)) => sat += 1,
                (SatResult::Unsat, SatResult::Unsat) => unsat += 1,
                (SatResult::Sat(_), SatResult::Unsat) | (SatResult::Unsat, SatResult::Sat(_)) => {
                    disagreements.push(format!("{name} seed {seed}: builtin {builtin:?} z3 {z3:?}\n{:?}", case.assertions))
                }
                _ => {}
            }
            builtin_unknown += matches!(builtin, SatResult::Unknown) as usize;
            z3_unknown += matches!(z3, SatResult::Unknown) as usize;
        }
        println!(
            "{name}: {per_generator} queries, {sat} SAT, {unsat} UNSAT, Unknown builtin {builtin_unknown} z3 {z3_unknown}; time builtin {builtin_time:?} z3 {z3_time:?}"
        );
    }
    assert!(disagreements.is_empty(), "{} disagreements:\n{}", disagreements.len(), disagreements.join("\n"));
}

#[test]
fn large_queries_run_isolated_and_the_session_continues() {
    let Ok(binary) = locate_z3() else { return };
    // A chain x_{i+1} == x_i + 1 over 3000 variables (~150 KB of text, over the size from
    // which a query runs between resets): x_last - x_0 is exactly 2999.
    let count = 3000;
    let xs: Vec<LinExpr> = (0..count).map(LinExpr::var).collect();
    let chain: Vec<BoolExpr> = (1..count).map(|i| BoolExpr::eq_lin(&xs[i], &xs[i - 1].add_constant(1))).collect();
    let with_gap = |gap: i64| {
        let mut assertions = chain.clone();
        assertions.push(BoolExpr::eq_lin(&xs[count - 1], &xs[0].add_constant(gap)));
        assertions
    };
    let SatResult::Sat(model) = z3_answer(&binary, 0, count, &with_gap(2999)) else { panic!("expected SAT") };
    assert_eq!(model.ints[count - 1] - model.ints[0], 2999);
    assert!(matches!(z3_answer(&binary, 0, count, &with_gap(3000)), SatResult::Unsat));
    // The next small query gets a model again (the reset session was set up anew).
    let SatResult::Sat(model) = z3_answer(&binary, 0, 1, &[BoolExpr::ge(&xs[0], &int(5))]) else { panic!("expected SAT") };
    assert!(model.ints[0] >= 5);
}

#[test]
fn paren_balance_handles_strings_pipes_and_comments() {
    assert_eq!(paren_balance("((b0 true) ; trailing ) ) comment"), 1);
    assert_eq!(paren_balance("(a \"has ) and (\" |quoted ) ( ; sym| )"), 0);
    assert_eq!(paren_balance("(\"escaped \"\" ) quote\")"), 0);
}

#[test]
fn smtlib_parses_negative_numerals_and_rejects_utf8_names_cleanly() {
    let atoms = [BoolExpr::Var(0), BoolExpr::LeZero(lin(&[(0, 1), (1, 1)], 0))];
    let query = smtlib::Query::new(1, 2, &atoms).unwrap();
    let model = query.parse_model("((b0 false) (i0 -42) (i1 (- (- 7))))").unwrap();
    assert_eq!((model.bools, model.ints), (vec![false], vec![-42, 7]));
    assert!(query.parse_model("((ä0 true))").is_none());
    assert!(query.parse_model("((i0 (- -170141183460469231731687303715884105728)))").is_none());
}

#[test]
fn select_backend_switches_back_to_builtin_and_reresolves_env() {
    let _guard = BACKEND_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let prev = std::env::var_os(Z3_PATH_ENV);
    if locate_z3().is_ok() {
        select_backend("z3").expect("select z3");
        assert!(is_selected());
        let mut s = Solver::new();
        let x = LinExpr::var(s.fresh_int());
        s.assert(BoolExpr::eq_lin(&x, &int(5)));
        assert!(matches!(s.check_sat(), SatResult::Sat(_)));
        assert!(super::process::has_session_on_current_thread());
        select_backend("builtin").expect("switch back to builtin");
        assert!(!is_selected());
        assert!(!super::process::has_session_on_current_thread());
    }
    std::env::set_var(Z3_PATH_ENV, "/nonexistent/bspec-z3-test-binary");
    assert!(select_backend("z3").is_err());
    assert!(!is_selected());
    match prev {
        Some(val) => std::env::set_var(Z3_PATH_ENV, val),
        None => std::env::remove_var(Z3_PATH_ENV),
    }
    select_backend("builtin").expect("restore builtin");
}

#[test]
fn bounded_reader_rejects_newlineless_stream_over_limit() {
    // Spawn `/bin/sh` emitting 64 KiB without any newline and verify `read_reply_bounded`
    // rejects it as oversized without waiting for a newline.
    let script_dir = std::env::temp_dir().join(format!("bspec-z3-stream-test-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&script_dir);
    let script = script_dir.join("fake_z3.sh");
    std::fs::write(&script, "#!/bin/sh\nhead -c 65536 /dev/zero | tr '\\0' 'a'\nsleep 5\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    let result = super::process::Z3Process::with_session(&script, |p| p.read_reply_bounded(2_000, 4_096));
    let _ = std::fs::remove_dir_all(&script_dir);
    assert!(matches!(result, Err(super::process::Failure::Broken(msg)) if msg.contains("exceeded maximum size")));
}
