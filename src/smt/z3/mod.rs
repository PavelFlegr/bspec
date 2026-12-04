//! Optional z3 backend for `Solver::check_sat`.
//!
//! The built-in solver stays the default and the only code path unless a command asks for
//! z3 (`--solver z3`, or `BSPEC_SOLVER=z3` for the web server). z3 is never linked: each
//! thread that solves keeps one `z3 -in` process and speaks SMT-LIB2 to it over pipes
//! (`process`), so the build keeps zero Cargo dependencies and works without z3 installed.
//!
//! Semantics match the built-in solver's: integers are unbounded `Int`s (z3 has bignums, so
//! coefficients near the `i64` limits are exact), an overflowed `LinExpr` (which carries no
//! value) answers `Unknown`, z3's `unknown` (timeout, incompleteness) is `Unknown`, and a
//! model whose values leave `i64` is `Unknown` as well (the built-in solver does the same).
//! `prefer_value` hints are ignored: they never change an answer, only which model is found.

pub mod process;
mod smtlib;

use std::path::{Path, PathBuf};
use std::sync::{OnceLock, RwLock};

use super::{BoolExpr, Model, SatResult, Solver, MAX_SEARCH_WORK};
use process::{Failure, Reply, Z3Process};

/// The z3 binary all solver queries go to; `None` means the built-in solver.
static Z3_BINARY: RwLock<Option<PathBuf>> = RwLock::new(None);

/// Environment variable naming the z3 binary (or `libz3.so`, next to which the binary is
/// looked up).
pub const Z3_PATH_ENV: &str = "BSPEC_Z3";

/// Environment variable overriding the per-query time limit of z3, in milliseconds.
pub const Z3_TIMEOUT_ENV: &str = "BSPEC_Z3_TIMEOUT_MS";

/// Per-query time limit of z3 by default. The built-in solver bounds each query by a work
/// budget instead (`MAX_SEARCH_WORK`); this plays the same role, so one hard query answers
/// `Unknown` (INCONCLUSIVE) instead of stalling the whole check.
const DEFAULT_QUERY_TIMEOUT_MS: u64 = 10_000;

/// Upper bound on `BSPEC_Z3_TIMEOUT_MS` (one hour, well within `u32` for z3's `:timeout` and
/// safe for `Duration` / `Instant` arithmetic).
const MAX_QUERY_TIMEOUT_MS: u64 = 3_600_000;

/// Selects the solver backend for every later query in this process, by name (`builtin` or
/// `z3`, as given to `--solver` or `BSPEC_SOLVER`). Selecting z3 locates and probes the
/// binary first, so a missing z3 is reported here rather than as INCONCLUSIVE findings.
pub fn select_backend(name: &str) -> Result<(), String> {
    match name {
        "builtin" => {
            *Z3_BINARY.write().unwrap_or_else(|e| e.into_inner()) = None;
            process::reset_current_thread();
            Ok(())
        }
        "z3" => {
            let binary = locate_z3()?;
            *Z3_BINARY.write().unwrap_or_else(|e| e.into_inner()) = Some(binary);
            Ok(())
        }
        other => Err(format!("unknown solver '{}' (expected 'builtin' or 'z3')", other)),
    }
}

/// Whether queries go to z3.
pub fn is_selected() -> bool {
    Z3_BINARY.read().unwrap_or_else(|e| e.into_inner()).is_some()
}

/// Drops this thread's warm `z3` process once the `z3` backend is no longer selected.
pub(super) fn drop_unused_session() {
    process::reset_current_thread();
}

/// Finds a working z3 binary: `$BSPEC_Z3` if set (an error if it does not work), else `z3` on
/// `PATH`, else a `third_party/z3/bin/z3` (or a sibling checkout's `bspec/third_party/...`)
/// above the current directory or this executable.
pub fn locate_z3() -> Result<PathBuf, String> {
    if let Some(configured) = std::env::var_os(Z3_PATH_ENV) {
        let configured = PathBuf::from(configured);
        let binary = binary_for(&configured);
        return probe(&binary).map(|()| binary).map_err(|why| {
            format!("{}={} does not point to a working z3 ({})", Z3_PATH_ENV, configured.display(), why)
        });
    }
    let candidates = path_candidates().chain(third_party_candidates());
    for candidate in candidates {
        if candidate.is_file() && probe(&candidate).is_ok() {
            return Ok(candidate);
        }
    }
    Err(format!(
        "z3 not found: set {} to the z3 binary (or libz3.so), put z3 on PATH, or use --solver builtin",
        Z3_PATH_ENV
    ))
}

/// `BSPEC_Z3` may name the shared library (the C API's usual handle); this backend talks to
/// the binary, which z3 distributions ship in the same directory.
fn binary_for(configured: &Path) -> PathBuf {
    let is_library = configured.file_name().is_some_and(|name| name.to_string_lossy().contains(".so"));
    match configured.parent() {
        Some(dir) if is_library => dir.join("z3"),
        _ => configured.to_path_buf(),
    }
}

fn path_candidates() -> impl Iterator<Item = PathBuf> {
    let path = std::env::var_os("PATH").unwrap_or_default();
    std::env::split_paths(&path).map(|dir| dir.join("z3")).collect::<Vec<_>>().into_iter()
}

fn third_party_candidates() -> impl Iterator<Item = PathBuf> {
    let starts = [std::env::current_dir().ok(), std::env::current_exe().ok()];
    let mut candidates = Vec::new();
    for start in starts.into_iter().flatten() {
        for dir in start.ancestors() {
            candidates.push(dir.join("third_party/z3/bin/z3"));
            candidates.push(dir.join("bspec/third_party/z3/bin/z3"));
        }
    }
    candidates.into_iter()
}

/// Runs `binary -version` and checks it is z3.
fn probe(binary: &Path) -> Result<(), String> {
    let output = std::process::Command::new(binary).arg("-version").output().map_err(|e| e.to_string())?;
    let banner = String::from_utf8_lossy(&output.stdout);
    if output.status.success() && banner.starts_with("Z3 version") {
        Ok(())
    } else {
        Err(format!("'{} -version' did not print a z3 version", binary.display()))
    }
}

fn query_timeout_ms(work_budget: usize) -> u64 {
    let full = std::env::var(Z3_TIMEOUT_ENV)
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(DEFAULT_QUERY_TIMEOUT_MS)
        .clamp(1, MAX_QUERY_TIMEOUT_MS);
    let work_budget = work_budget.min(MAX_SEARCH_WORK);
    // A smaller work budget (`check_sat_within`) asks for a proportionally quicker try.
    (full as u128 * work_budget as u128 / MAX_SEARCH_WORK as u128).max(1) as u64
}

/// `solver.check_sat_within(work_budget)` answered by the selected z3.
pub(super) fn check_sat(solver: &Solver, work_budget: usize) -> SatResult {
    let binary = Z3_BINARY
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
        .expect("z3 backend used without being selected");
    check_sat_with(&binary, solver, work_budget)
}

/// `check_sat` against the z3 at `binary`, whichever backend is selected (for comparing the
/// backends).
pub fn check_sat_with(binary: &Path, solver: &Solver, work_budget: usize) -> SatResult {
    let (num_bool_vars, num_int_vars) = solver.effective_var_counts();
    let Some(query) = smtlib::Query::new(num_bool_vars, num_int_vars, &solver.assertions) else {
        // An overflowed expression has no value to send; the built-in solver gives up too.
        return SatResult::Unknown;
    };
    let timeout_ms = query_timeout_ms(work_budget);
    let script = query.script();
    log_query(|| format!("(push 1)\n{}(pop 1)\n", script));
    let answer = Z3Process::with_session(binary, |z3| {
        z3.run_query(script.len(), timeout_ms, |z3| {
            let answer = check_in_scope(z3, &query, &script, timeout_ms)?;
            let Answer::SatOutsideI64 = answer else { return Ok(answer) };
            // z3 may give a variable the formula leaves (nearly) free a value outside i64,
            // which the verifier cannot use. Ask again for a model inside i64; without one the
            // query is undecided (the built-in solver only finds i64 models and gives up too).
            Ok(match check_in_scope(z3, &query, &query.within_i64_script(), timeout_ms)? {
                // SAT, only not within i64.
                Answer::Unsat => Answer::SatOutsideI64,
                within_i64 => within_i64,
            })
        })
    });
    let mut model = match answer {
        Ok(Answer::Sat(model)) => model,
        Ok(Answer::Unsat) => return SatResult::Unsat,
        Ok(Answer::SatOutsideI64 | Answer::Unknown) | Err(_) => return SatResult::Unknown,
    };
    model.bools.resize(num_bool_vars, false);
    model.ints.resize(num_int_vars, 0);
    debug_assert!(
        solver.assertions.iter().all(|a| holds(a, &model)),
        "z3 model {model:?} violates the assertions {:?}",
        solver.assertions
    );
    SatResult::Sat(model)
}

/// z3's answer to one `(check-sat)` of a query.
enum Answer {
    Sat(Model),
    /// SAT, but the model has a value outside i64 (or could not be read).
    SatOutsideI64,
    Unsat,
    Unknown,
}

/// Sends `commands` (ending in `(check-sat)`) into the open scope of `query` and reads the
/// answer. The model's values are asked for in the same write, saving a round trip per query
/// (after `unsat` z3 answers that request with an error, which is ignored).
fn check_in_scope(z3: &mut Z3Process, query: &smtlib::Query, commands: &str, timeout_ms: u64) -> Result<Answer, Failure> {
    let mut script = commands.to_string();
    if query.has_variables() {
        script.push_str(&query.get_value_command());
    }
    z3.send(&script)?;
    let verdict = z3.read_verdict(timeout_ms)?;
    let values = if query.has_variables() { Some(z3.read_reply(timeout_ms)?) } else { None };
    Ok(match (verdict, values) {
        (Reply::Unsat, _) => Answer::Unsat,
        (Reply::Unknown, _) => Answer::Unknown,
        (Reply::Sat, None) => Answer::Sat(Model { bools: Vec::new(), ints: Vec::new() }),
        (Reply::Sat, Some(values)) => query.parse_model(&values).map_or(Answer::SatOutsideI64, Answer::Sat),
    })
}

/// Appends the text of `script()` to the file named by `BSPEC_Z3_LOG`, if set: a transcript z3 can replay
/// (`z3 file`, after `smtlib::SESSION_SETUP`) to reproduce or profile a run's queries.
fn log_query(script: impl FnOnce() -> String) {
    use std::io::Write as _;
    static LOG: OnceLock<Option<std::sync::Mutex<std::fs::File>>> = OnceLock::new();
    let log = LOG.get_or_init(|| {
        let path = std::env::var_os("BSPEC_Z3_LOG")?;
        std::fs::OpenOptions::new().append(true).create(true).open(path).ok().map(std::sync::Mutex::new)
    });
    if let Some(file) = log {
        let _ = file.lock().map(|mut f| f.write_all(script().as_bytes()));
    }
}

/// Whether `expr` holds in `model` (exact, in i128), to validate z3's models in debug builds.
/// An atom whose value leaves i128 (only with many huge terms) is not checked.
fn holds(expr: &BoolExpr, model: &Model) -> bool {
    match expr {
        BoolExpr::True => true,
        BoolExpr::False => false,
        BoolExpr::Var(v) => model.bools[*v],
        BoolExpr::LeZero(e) => {
            let value = e.terms.iter().try_fold(e.constant as i128, |sum, &(v, k)| {
                (k as i128).checked_mul(model.ints[v] as i128).and_then(|term| sum.checked_add(term))
            });
            value.is_none_or(|value| value <= 0)
        }
        BoolExpr::Not(inner) => !holds(inner, model),
        BoolExpr::And(items) => items.iter().all(|e| holds(e, model)),
        BoolExpr::Or(items) => items.iter().any(|e| holds(e, model)),
    }
}

#[cfg(test)]
mod tests;
