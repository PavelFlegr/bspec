//! `/api/import`, checked off the DB thread.
//!
//! Checking an import means parsing it and running layer resolution and sema on every layer
//! view, then storing it in a scratch DB to see that the stored copy says the same. For a
//! large spec (thousands of groups in one chain) that took minutes or exhausted memory, and
//! it ran on the single DB thread with no deadline, so one import stalled or crashed the
//! whole server. Now, like `/api/optimize`, the connection thread has the import checked on a
//! worker within `IMPORT_CHECK_BUDGET`, and the DB thread only stores the checked result.
//!
//! Parsing and sema cannot be interrupted, so the budget is enforced by waiting for the
//! worker no longer than that: an import still being checked is refused, and the worker is
//! left to finish on its own. Only one import is checked at a time, so refused imports
//! cannot pile up workers.

use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use crate::ast::Spec;
use crate::db::{self, Db, ViewCheck};
use crate::deep_stack::PIPELINE_STACK_BYTES;

/// Wall-clock time an import may take to be checked before it is refused.
pub const IMPORT_CHECK_BUDGET: Duration = Duration::from_secs(15);

/// The label imported source is parsed under (it appears in error messages).
const IMPORT_LABEL: &str = "import.bspec";

/// An import that passed every check, ready to be stored.
pub struct PreparedImport {
    pub spec: Spec,
    /// What the DB renders after storing `spec`; the stored-copy check was made on this.
    pub stored_source: String,
}

/// Why an import was not prepared.
#[derive(Debug)]
pub enum NotPrepared {
    /// Another import is being checked; nothing was done, so retrying later is safe.
    Busy,
    /// The spec does not check (or cannot be stored exactly); the message says why.
    Rejected(String),
    /// Checking did not finish within the budget: the spec is too large for the studio.
    OverBudget(String),
}

/// Set while a worker checks an import, until that worker really ends (also after its
/// client was refused for exceeding the budget).
static IMPORT_CHECK_RUNNING: AtomicBool = AtomicBool::new(false);

struct ReleaseImportCheck;

impl Drop for ReleaseImportCheck {
    fn drop(&mut self) {
        IMPORT_CHECK_RUNNING.store(false, Ordering::SeqCst);
    }
}

/// Checks `source` for import on a worker thread, waiting at most `budget` for it.
pub fn prepare(source: String, budget: Duration) -> Result<PreparedImport, NotPrepared> {
    if IMPORT_CHECK_RUNNING.swap(true, Ordering::SeqCst) {
        return Err(NotPrepared::Busy);
    }
    // Moved into the worker, so the flag is released when the worker ends, or right away
    // if it cannot be started (the closure owning it is then dropped).
    let release = ReleaseImportCheck;
    let deadline = Instant::now() + budget;
    let (result_sender, result_receiver) = mpsc::channel();
    let worker = move || {
        let result = panic::catch_unwind(AssertUnwindSafe(|| check_import(&source, deadline)))
            .unwrap_or_else(|_| Err(NotPrepared::Rejected("internal error while checking the import".to_string())));
        // Free the slot before handing the result over: once the client has its answer it
        // may send the next import at once, which must not find this finished check still
        // holding the slot ("another import is being checked").
        drop(release);
        let _ = result_sender.send(result);
    };
    // Parsing and sema recurse over the spec's nesting: give them the deep stack.
    thread::Builder::new()
        .name("bspec-import-check".to_string())
        .stack_size(PIPELINE_STACK_BYTES)
        .spawn(worker)
        .map_err(|e| NotPrepared::Rejected(format!("cannot check the import: {}", e)))?;
    match result_receiver.recv_timeout(budget) {
        Ok(result) => result,
        Err(mpsc::RecvTimeoutError::Timeout) => Err(over_budget(budget)),
        Err(mpsc::RecvTimeoutError::Disconnected) => Err(NotPrepared::Rejected("internal error while checking the import".to_string())),
    }
}

fn over_budget(budget: Duration) -> NotPrepared {
    NotPrepared::OverBudget(format!(
        "spec rejected: checking it took longer than the {} s the studio allows; it is too large or complex to edit here (nothing was changed)",
        budget.as_secs_f64()
    ))
}

/// Every check `Db::import_checked` makes, giving up once `deadline` has passed.
fn check_import(source: &str, deadline: Instant) -> Result<PreparedImport, NotPrepared> {
    let rejected = |message: String| NotPrepared::Rejected(message);
    let spec = db::parse_source(IMPORT_LABEL, source).map_err(rejected)?;
    reject_import_lines(&spec)?;
    db::check_subsystem_lines(source).map_err(rejected)?;
    db::check_layer_count(&spec).map_err(rejected)?;
    for view in db::layer_views(&spec) {
        check_deadline(deadline)?;
        db::check_views(IMPORT_LABEL, &spec, std::slice::from_ref(&view), ViewCheck::Semantics)
            .map_err(|e| rejected(format!("spec rejected: {}", e)))?;
    }
    check_deadline(deadline)?;
    let stored_source = render_as_stored(&spec).map_err(rejected)?;
    check_deadline(deadline)?;
    Ok(PreparedImport { spec, stored_source })
}

/// The studio stores one document; the files an `import` line names are not read (the
/// server has no business reading files a request names), so the line would be dropped
/// silently and the stored spec would lack everything they declare.
fn reject_import_lines(spec: &Spec) -> Result<(), NotPrepared> {
    match spec.imports.first() {
        None => Ok(()),
        Some(path) => Err(NotPrepared::Rejected(format!(
            "spec rejected: `import \"{}\"` is not supported here; the studio stores a single document, so paste the imported declarations in instead (or use `bspec-rs load`)",
            path
        ))),
    }
}

fn check_deadline(deadline: Instant) -> Result<(), NotPrepared> {
    if Instant::now() >= deadline {
        Err(over_budget(IMPORT_CHECK_BUDGET))
    } else {
        Ok(())
    }
}

/// Stores `spec` in a scratch DB (refused unless the stored copy says exactly what `spec`
/// says) and returns what that DB renders.
fn render_as_stored(spec: &Spec) -> Result<String, String> {
    let scratch = Db::open(":memory:")?;
    scratch.store_exactly(spec)?;
    scratch.render_all_bspec()
}

/// Stores a prepared import, replacing the whole spec. It does not depend on what the DB
/// held before, so (unlike an optimization) it is stored whatever was written meanwhile:
/// as if it had arrived after those writes.
pub fn apply(db: &Db, prepared: &PreparedImport) -> Result<(), String> {
    db.replace_from_spec_if(&prepared.spec, || {
        if db.render_all_bspec()? == prepared.stored_source {
            Ok(())
        } else {
            Err("internal error: the stored import differs from the checked one".to_string())
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const SPEC: &str = "layer base\nresource R { states { A } initial A }\nlayer eng refines base\n";

    /// Imports are checked one at a time; these tests share that slot.
    static ONE_AT_A_TIME: std::sync::Mutex<()> = std::sync::Mutex::new(());

    fn prepare_alone(source: &str, budget: Duration) -> Result<PreparedImport, NotPrepared> {
        let _alone = wait_for_free_slot();
        prepare(source.to_string(), budget)
    }

    /// Holds the tests' turn until dropped, once no worker holds the slot.
    fn wait_for_free_slot() -> std::sync::MutexGuard<'static, ()> {
        let alone = ONE_AT_A_TIME.lock().unwrap_or_else(|p| p.into_inner());
        while IMPORT_CHECK_RUNNING.load(Ordering::SeqCst) {
            thread::sleep(Duration::from_millis(10)); // a refused worker still finishing
        }
        alone
    }

    #[test]
    fn a_checked_import_is_stored_as_checked() {
        let prepared = prepare_alone(SPEC, IMPORT_CHECK_BUDGET).expect("prepared");
        let db = Db::open(":memory:").unwrap();
        apply(&db, &prepared).unwrap();
        assert_eq!(db.render_all_bspec().unwrap(), prepared.stored_source);
        assert!(prepared.stored_source.contains("layer eng refines base"));
    }

    #[test]
    fn invalid_specs_and_import_lines_are_rejected() {
        let typo = "layer base\nresource R { states { A } initial Typo }\n";
        assert!(matches!(prepare_alone(typo, IMPORT_CHECK_BUDGET), Err(NotPrepared::Rejected(e)) if e.contains("Typo")));
        let with_import = format!("import \"other.bspec\"\n{}", SPEC);
        assert!(matches!(
            prepare_alone(&with_import, IMPORT_CHECK_BUDGET),
            Err(NotPrepared::Rejected(e)) if e.contains("import \"other.bspec\"")
        ));
        let subsystems_after_layers = "layer base\nsubsystem A\nresource R { states { A } initial A }\nlayer eng refines base\nsubsystem B\n";
        assert!(matches!(
            prepare_alone(subsystems_after_layers, IMPORT_CHECK_BUDGET),
            Err(NotPrepared::Rejected(e)) if e.contains("not right before a `layer` line")
        ));
    }

    /// The slot is free as soon as an import's result is known: back-to-back imports from
    /// one client were refused as Busy while the finished worker had not yet ended.
    #[test]
    fn back_to_back_imports_are_never_busy() {
        let _alone = wait_for_free_slot();
        for attempt in 0..200 {
            let outcome = prepare(SPEC.to_string(), IMPORT_CHECK_BUDGET);
            assert!(outcome.is_ok(), "import {} was refused: {:?}", attempt, outcome.err());
        }
    }

    /// A long chain of groups takes a while to check; with a tiny budget the import is
    /// refused as too large instead of holding anyone up, and the slot is freed afterwards.
    #[test]
    fn an_import_that_overruns_its_budget_is_refused() {
        let mut source = String::from("layer base\ngroup g0\n");
        for i in 1..2000 {
            source.push_str(&format!("group g{} in g{}\n", i, i - 1));
        }
        let alone = wait_for_free_slot();
        // Timed from here: waiting for the other tests' turn is not the import's wait.
        let started = Instant::now();
        let outcome = prepare(source, Duration::from_millis(1));
        assert!(matches!(outcome, Err(NotPrepared::OverBudget(_))), "{:?}", outcome.err());
        assert!(started.elapsed() < Duration::from_secs(1), "waited {:?}", started.elapsed());
        drop(alone);
        assert!(prepare_alone(SPEC, IMPORT_CHECK_BUDGET).is_ok(), "the slot was not freed");
    }
}
