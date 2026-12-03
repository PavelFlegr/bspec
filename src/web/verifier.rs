//! Verification of layer views for the web studio, off the DB thread.
//!
//! Verifying a view re-parses the whole spec and runs every check, which for a large spec
//! takes seconds per view and a lot of memory. Doing that for all (up to 64) views on the
//! single DB thread for every state response let one GET hold every other request for
//! minutes. Instead one worker thread verifies one view at a time:
//! - the view a client is looking at first, on demand; the client waits a bounded time and
//!   otherwise gets "pending" and asks again;
//! - the other views in the background, but only while the source version's total
//!   background time stays small, so a huge spec does not keep a core busy after every edit;
//! - each view within a time budget, reporting "budget exceeded" instead of running on. The
//!   solver itself watches the budget (`smt::cancellation`), so even one slow check stops on
//!   time;
//! - a job for an outdated version is cancelled as soon as a newer version arrives, and a
//!   background job as soon as a client asks for another view, so neither waits behind it.
//!
//! Reports are cached per rendered source version and keep at most
//! `MAX_STORED_FINDINGS` distinct findings, so memory stays bounded however many a spec
//! produces.

use std::collections::{HashMap, HashSet};
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread;
use std::time::{Duration, Instant};

use crate::ast::Spec;
use crate::deep_stack::PIPELINE_STACK_BYTES;
use crate::layers;
use crate::parser;
use crate::sema;
use crate::smt::cancellation;
use crate::verify::{self, VerifyFinding, VerifyOptions};

/// Time budget of one view's checks (parsing and sema are not interruptible).
pub const VIEW_VERIFY_BUDGET: Duration = Duration::from_secs(10);
/// Background verification of views nobody asked for stops once a source version has used
/// this much verification time; such views are verified when they are requested.
const BACKGROUND_BUDGET: Duration = Duration::from_secs(2);
/// Distinct findings kept per view; `finding_count` still counts all of them.
pub const MAX_STORED_FINDINGS: usize = 100;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReportStatus {
    /// Every check ran.
    Verified,
    /// The view does not parse, resolve or pass sema; `errors` says why.
    SpecErrors,
    /// The checks did not finish within the budget; `findings` are the ones found so far.
    BudgetExceeded,
}

impl ReportStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            ReportStatus::Verified => "verified",
            ReportStatus::SpecErrors => "errors",
            ReportStatus::BudgetExceeded => "budget_exceeded",
        }
    }
}

pub struct LayerReport {
    pub status: ReportStatus,
    pub elapsed_ms: f64,
    pub errors: Vec<String>,
    /// Distinct findings, at most `MAX_STORED_FINDINGS`.
    pub findings: Vec<VerifyFinding>,
    /// Number of distinct findings, including those not kept.
    pub finding_count: usize,
}

impl LayerReport {
    pub fn ok(&self) -> bool {
        self.status == ReportStatus::Verified && self.finding_count == 0
    }
}

/// The `layer_name` view of `source`, parsed, resolved and sema-checked.
fn checked_view(source: &str, layer_name: &str) -> Result<Spec, Vec<String>> {
    let mut spec = Spec::default();
    parser::parse_into_spec(layer_name, source, &mut spec).map_err(|e| vec![e])?;
    layers::resolve_layers(layer_name, &mut spec, Some(layer_name))?;
    sema::sema_check(layer_name, &mut spec)?;
    Ok(spec)
}

const OPTIONS: VerifyOptions = VerifyOptions { scope: 3, json_mode: false };

/// Runs the checks on `spec` until `deadline` or until `cancel` is set. Returns the findings
/// and whether every check ran to completion.
///
/// The verifier itself checks `deadline` between checks, including while it sets up (see
/// `verify_spec_collect_until`); the solver gives up on the query it is running.
fn run_checks(spec: &Spec, deadline: Instant, cancel: Arc<AtomicBool>) -> (Vec<VerifyFinding>, bool) {
    let ((findings, all_checks_ran), solver_gave_up) =
        cancellation::run_cancellable(deadline, cancel, || verify::verify_spec_collect_until(spec, OPTIONS, deadline));
    let complete = all_checks_ran && !solver_gave_up;
    (findings_to_keep(findings, complete, solver_gave_up), complete)
}

/// Findings some check derives from a solver answer of "unknown" taken as "possible", which
/// is only safe when the run is complete:
/// - `LIVENESS_VIOLATION`: an undecided state transition is kept as possible (it may open a
///   way into a trap). A complete run also reports that liveness was undecided, but a run
///   cut short stops before that note, and a cut-short query is "unknown" too.
/// - `CONFUSED_DEPUTY`: a write the solver could not prove to be a credit counts as a debit.
///
/// Other checks need a "sat" answer (a counterexample) to report, or treat "unknown" as
/// "no finding" (e.g. dead branches need an "unsat" proof).
const KINDS_TRUSTING_UNDECIDED_ANSWERS: &[&str] = &["LIVENESS_VIOLATION", "CONFUSED_DEPUTY"];

/// The findings a report keeps. A run cut short drops the kinds that may rest on a query that
/// was interrupted (`KINDS_TRUSTING_UNDECIDED_ANSWERS`); and when the solver gave up on a
/// query, also `INCONCLUSIVE`: "the solver could not decide" is not true of a query that was
/// merely cut short. The report is marked incomplete (budget exceeded) anyway.
fn findings_to_keep(findings: Vec<VerifyFinding>, complete: bool, solver_gave_up: bool) -> Vec<VerifyFinding> {
    if complete {
        return findings;
    }
    findings
        .into_iter()
        .filter(|f| !KINDS_TRUSTING_UNDECIDED_ANSWERS.contains(&f.kind.as_str()))
        .filter(|f| !(solver_gave_up && f.kind == "INCONCLUSIVE"))
        .collect()
}

/// Checks the `layer_name` view of `source` and verifies it until `deadline` (or until
/// `cancel` is set, which also reports the budget as exceeded).
pub fn verify_layer(source: &str, layer_name: &str, deadline: Instant, cancel: Arc<AtomicBool>) -> LayerReport {
    let start = Instant::now();
    let elapsed_ms = || start.elapsed().as_secs_f64() * 1000.0;
    let spec = match checked_view(source, layer_name) {
        Ok(spec) => spec,
        Err(errors) => {
            return LayerReport {
                status: ReportStatus::SpecErrors,
                elapsed_ms: elapsed_ms(),
                errors,
                findings: Vec::new(),
                finding_count: 0,
            }
        }
    };
    // Parsing and sema cannot be interrupted; if they used up the budget, do not start
    // setting up the checks (which for a large spec costs much time and memory of its own).
    if Instant::now() >= deadline || cancel.load(Ordering::Relaxed) {
        return LayerReport {
            status: ReportStatus::BudgetExceeded,
            elapsed_ms: elapsed_ms(),
            errors: Vec::new(),
            findings: Vec::new(),
            finding_count: 0,
        };
    }
    let (all_findings, complete) = run_checks(&spec, deadline, cancel);
    let (findings, finding_count) = distinct_findings(all_findings, MAX_STORED_FINDINGS);
    LayerReport {
        status: if complete { ReportStatus::Verified } else { ReportStatus::BudgetExceeded },
        elapsed_ms: elapsed_ms(),
        errors: Vec::new(),
        findings,
        finding_count,
    }
}

/// Every finding of the `layer_name` view, for comparisons that need the complete list
/// (the optimizer's "no new findings" check). An error if the view has spec errors or its
/// verification does not finish by `deadline`.
pub fn all_findings_by(source: &str, layer_name: &str, deadline: Instant) -> Result<Vec<VerifyFinding>, String> {
    let spec = checked_view(source, layer_name).map_err(|errors| format!("layer '{}' has errors: {}", layer_name, errors.join("; ")))?;
    match run_checks(&spec, deadline, Arc::new(AtomicBool::new(false))) {
        (findings, true) => Ok(findings),
        (_, false) => Err(format!("verifying layer '{}' exceeded the time budget", layer_name)),
    }
}

/// Drops repeated findings (same kind, subject, branch, rule and message) and keeps the
/// first `keep` distinct ones. Returns them with the number of distinct findings.
pub fn distinct_findings(findings: Vec<VerifyFinding>, keep: usize) -> (Vec<VerifyFinding>, usize) {
    let mut seen = HashSet::new();
    let mut kept = Vec::new();
    let mut distinct = 0;
    for f in findings {
        let key = (f.kind.clone(), f.subject.clone(), f.branch.clone(), f.rule.clone(), f.message.clone());
        if seen.insert(key) {
            distinct += 1;
            if kept.len() < keep {
                kept.push(f);
            }
        }
    }
    (kept, distinct)
}

/// One rendered version of the spec. `generation` increases whenever the rendered source
/// changes, so the verifier can tell a newer version from a stale one.
#[derive(Clone)]
pub struct SourceVersion {
    pub generation: u64,
    pub source: Arc<str>,
    pub layer_names: Arc<Vec<String>>,
}

/// The view the worker is verifying right now.
struct RunningJob {
    layer: String,
    requested: bool,
    /// Set to make the solver give up, when nobody wants the result any more.
    cancel: Arc<AtomicBool>,
}

#[derive(Default)]
struct Queue {
    current: Option<SourceVersion>,
    reports: HashMap<String, Arc<LayerReport>>,
    /// Requested views of `current`, most recently requested first.
    requested: Vec<String>,
    background_time: Duration,
    running: Option<RunningJob>,
}

impl Queue {
    /// Switches to `version` if it is newer; returns false if `version` is stale. A job still
    /// verifying an older version is cancelled: its report could never be served.
    fn adopt(&mut self, version: &SourceVersion) -> bool {
        let current_generation = self.current.as_ref().map(|c| c.generation);
        match current_generation {
            Some(g) if g > version.generation => false,
            Some(g) if g == version.generation => true,
            _ => {
                let running = self.running.take();
                if let Some(job) = &running {
                    job.cancel.store(true, Ordering::Relaxed);
                }
                *self = Queue { current: Some(version.clone()), running, ..Queue::default() };
                true
            }
        }
    }

    /// Cancels a background job of another view so the requested `layer` is verified next;
    /// the cancelled view is verified again later.
    fn preempt_background_job_for(&mut self, layer: &str) {
        if let Some(job) = &self.running {
            if !job.requested && job.layer != layer {
                job.cancel.store(true, Ordering::Relaxed);
            }
        }
    }

    /// The next view to verify and whether a client asked for it.
    fn next_view(&mut self) -> Option<(SourceVersion, String, bool)> {
        let version = self.current.clone()?;
        self.requested.retain(|name| !self.reports.contains_key(name));
        if let Some(name) = self.requested.first() {
            return Some((version, name.clone(), true));
        }
        if self.background_time >= BACKGROUND_BUDGET {
            return None;
        }
        let name = version.layer_names.iter().find(|name| !self.reports.contains_key(*name))?.clone();
        Some((version, name, false))
    }
}

/// Handle to the verifier thread; cheap to clone into connection threads.
#[derive(Clone)]
pub struct VerifyService {
    shared: Arc<(Mutex<Queue>, Condvar)>,
}

impl VerifyService {
    pub fn start() -> Self {
        let service = VerifyService { shared: Arc::new((Mutex::new(Queue::default()), Condvar::new())) };
        let worker = service.clone();
        // Parsing, sema and the checks recurse over the spec's nesting; a default 2 MB thread
        // stack overflows (an uncatchable abort of the whole server) on deeply nested specs.
        thread::Builder::new()
            .name("bspec-verifier".to_string())
            .stack_size(PIPELINE_STACK_BYTES)
            .spawn(move || worker.run_worker())
            .expect("failed to spawn the verifier thread");
        service
    }

    fn lock(&self) -> MutexGuard<'_, Queue> {
        // A panic while holding the lock cannot leave the queue inconsistent (every update
        // is a single assignment), so a poisoned lock is still usable.
        self.shared.0.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// The report of `layer` in `version`, verifying it first if needed. Waits at most
    /// `wait`; `None` means it is not ready yet (or `version` is already outdated).
    pub fn report_within(&self, version: &SourceVersion, layer: &str, wait: Duration) -> Option<Arc<LayerReport>> {
        let deadline = Instant::now() + wait;
        let mut queue = self.lock();
        if !queue.adopt(version) {
            return None;
        }
        if let Some(report) = queue.reports.get(layer) {
            return Some(Arc::clone(report));
        }
        queue.requested.retain(|name| name != layer);
        queue.requested.insert(0, layer.to_string());
        queue.preempt_background_job_for(layer);
        self.shared.1.notify_all();
        loop {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return None;
            }
            queue = self.shared.1.wait_timeout(queue, remaining).unwrap_or_else(|p| p.into_inner()).0;
            if queue.current.as_ref().map(|c| c.generation) != Some(version.generation) {
                return None;
            }
            if let Some(report) = queue.reports.get(layer) {
                return Some(Arc::clone(report));
            }
        }
    }

    /// The report of `layer` in `version` if it is already known.
    pub fn cached_report(&self, version: &SourceVersion, layer: &str) -> Option<Arc<LayerReport>> {
        let mut queue = self.lock();
        if !queue.adopt(version) {
            return None;
        }
        self.shared.1.notify_all(); // a new version may have background work
        queue.reports.get(layer).cloned()
    }

    fn run_worker(&self) {
        let mut queue = self.lock();
        loop {
            let Some((version, layer, requested)) = queue.next_view() else {
                queue = self.shared.1.wait(queue).unwrap_or_else(|p| p.into_inner());
                continue;
            };
            let cancel = Arc::new(AtomicBool::new(false));
            queue.running = Some(RunningJob {
                layer: layer.clone(),
                requested,
                cancel: Arc::clone(&cancel),
            });
            drop(queue);
            let started = Instant::now();
            let report = panic::catch_unwind(AssertUnwindSafe(|| {
                verify_layer(&version.source, &layer, started + VIEW_VERIFY_BUDGET, Arc::clone(&cancel))
            }))
            .unwrap_or_else(|_| LayerReport {
                status: ReportStatus::SpecErrors,
                elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
                errors: vec!["internal error while verifying this layer".to_string()],
                findings: Vec::new(),
                finding_count: 0,
            });
            queue = self.lock();
            queue.running = None;
            if queue.current.as_ref().map(|c| c.generation) == Some(version.generation) {
                if !requested {
                    queue.background_time += started.elapsed();
                }
                // A cancelled job's report reflects the cancellation, not the view's budget.
                if !cancel.load(Ordering::Relaxed) {
                    queue.reports.insert(layer, Arc::new(report));
                }
            }
            self.shared.1.notify_all();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SPEC: &str = "layer base\nresource R { states { A } initial A v: int }\n\
                        rule Pos { forall r: R => r.v >= 0 }\n\
                        action Dec(r: R) { on Ok { tx locks(r) { r.v = r.v - 1 } } }\n";

    #[test]
    fn a_spent_budget_is_reported_instead_of_running_on() {
        let never = || Arc::new(AtomicBool::new(false));
        let report = verify_layer(SPEC, "base", Instant::now(), never());
        assert_eq!(report.status, ReportStatus::BudgetExceeded);
        assert!(!report.ok());
        let report = verify_layer(SPEC, "base", Instant::now() + VIEW_VERIFY_BUDGET, never());
        assert_eq!(report.status, ReportStatus::Verified);
        assert!(report.finding_count > 0);
    }

    /// A spec whose one action has `10 * size` `if` arms writing two rows that may be the same
    /// row; with 80 the checks run for over ten seconds in a debug build (about three in release),
    /// most of it inside single solver queries. (With conflict learning in the solver, 20 no
    /// longer outlasts the half-second budgets below reliably.)
    pub fn slow_spec(size: usize) -> String {
        let mut source = String::from(
            "layer base\nresource Account { states { Active } initial Active balance: int note: int }\n\
             rule NonNeg { forall a: Account => a.balance >= 0 }\n\
             action W(a: Account, c: Account) {\n on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n on Ok {\n  tx \"T\" locks(a, c) {\n",
        );
        for i in 0..10 * size {
            source.push_str(&format!(
                "   if a.note == {} {{ a.balance = a.balance + 1 c.balance = c.balance - 1 }}\n",
                i
            ));
        }
        source.push_str("  }\n }\n}\n");
        source
    }

    /// The budget holds even while one solver query is running, and so does cancellation.
    #[test]
    fn slow_checks_stop_at_the_deadline_or_when_cancelled() {
        let source = slow_spec(80);
        let started = Instant::now();
        let report = verify_layer(&source, "base", started + Duration::from_millis(500), Arc::new(AtomicBool::new(false)));
        assert_eq!(report.status, ReportStatus::BudgetExceeded);
        assert!(started.elapsed() < Duration::from_secs(5), "ran {:?} past a 0.5 s budget", started.elapsed());
        assert!(report.findings.iter().all(|f| f.kind != "INCONCLUSIVE"), "cut-short queries are not inconclusive");

        let cancel = Arc::new(AtomicBool::new(false));
        let canceller = {
            let cancel = Arc::clone(&cancel);
            thread::spawn(move || {
                thread::sleep(Duration::from_millis(500));
                cancel.store(true, Ordering::Relaxed);
            })
        };
        let started = Instant::now();
        let report = verify_layer(&source, "base", started + Duration::from_secs(3600), cancel);
        canceller.join().unwrap();
        assert_eq!(report.status, ReportStatus::BudgetExceeded);
        assert!(started.elapsed() < Duration::from_secs(5), "ran {:?} after being cancelled", started.elapsed());
    }

    /// A newer version cancels the job verifying an older one, so it is verified promptly.
    #[test]
    fn a_newer_version_does_not_wait_for_a_slow_older_one() {
        let service = VerifyService::start();
        let version = |generation: u64, source: String| SourceVersion {
            generation,
            source: Arc::from(source),
            layer_names: Arc::new(vec!["base".to_string()]),
        };
        let slow = version(1, slow_spec(80));
        assert!(service.report_within(&slow, "base", Duration::from_millis(300)).is_none(), "the slow view is still running");
        let started = Instant::now();
        let quick = version(2, "layer base\nresource R { states { A } initial A }\n".to_string());
        let report = service.report_within(&quick, "base", Duration::from_secs(30)).expect("verified");
        assert!(report.ok());
        assert!(started.elapsed() < Duration::from_secs(5), "waited {:?} for the outdated job", started.elapsed());
    }

    /// The worker has the deep pipeline stack: a spec nested just below the parser's limit
    /// used to overflow its 2 MB stack and abort the whole (debug-built) server.
    #[test]
    fn deeply_nested_specs_do_not_overflow_the_worker_stack() {
        let depth = 180;
        let mut flow = "assume true".to_string();
        for _ in 0..depth {
            flow = format!("if a.v > 0 {{ {} }}", flow);
        }
        let parens = format!("{}a.v > 0{}", "(".repeat(depth), ")".repeat(depth));
        let source = format!(
            "layer base\nresource A {{ states {{ X }} initial X v: int }}\nrule R {{ forall a: A => {} or true }}\n\
             action F(a: A) {{ on NotFound on ResourceUnavailable on Timeout on ConcurrencyConflict on Ok {{ tx locks(a) {{ {} }} }} }}\n",
            parens, flow
        );
        let service = VerifyService::start();
        let version = SourceVersion { generation: 1, source: Arc::from(source), layer_names: Arc::new(vec!["base".to_string()]) };
        let report = service.report_within(&version, "base", Duration::from_secs(60)).expect("verified");
        assert_eq!(report.status, ReportStatus::Verified, "{:?}", report.errors);
    }

    fn finding(kind: &str, subject: &str) -> VerifyFinding {
        VerifyFinding {
            kind: kind.to_string(),
            subject: subject.to_string(),
            branch: None,
            rule: None,
            loc: crate::ast::SrcLoc { line: 1, col: 1, file: 0 },
            message: "m".to_string(),
            counterexample_json: None,
        }
    }

    /// A run cut short keeps only findings that do not rest on "unknown" solver answers: an
    /// interrupted query answers "unknown", which liveness takes as a possible transition.
    #[test]
    fn a_cut_short_run_drops_findings_that_trust_undecided_answers() {
        let kinds = |findings: Vec<VerifyFinding>| findings.into_iter().map(|f| f.kind).collect::<Vec<_>>();
        let all = || {
            ["LIVENESS_VIOLATION", "CONFUSED_DEPUTY", "INCONCLUSIVE", "INVARIANT_VIOLATION"]
                .iter()
                .map(|kind| finding(kind, "S"))
                .collect::<Vec<_>>()
        };
        assert_eq!(kinds(findings_to_keep(all(), true, false)).len(), 4);
        assert_eq!(kinds(findings_to_keep(all(), false, false)), ["INCONCLUSIVE", "INVARIANT_VIOLATION"]);
        assert_eq!(kinds(findings_to_keep(all(), false, true)), ["INVARIANT_VIOLATION"]);
    }

    /// Sema can use up a view's budget on its own; the checks' setup (quadratic in a chain of
    /// groups) must then not start at all.
    #[test]
    fn no_check_setup_starts_once_the_budget_is_spent() {
        // A deadline that has already passed by the time sema finishes stands in for a spec
        // whose parsing and sema used up the whole budget (sema is near-linear now, so no
        // valid spec is reliably slow enough to exhaust it on its own).
        let mut source = String::from("layer base\ngroup g0\n");
        for i in 1..1000 {
            source.push_str(&format!("group g{} in g{}\n", i, i - 1));
        }
        let started = Instant::now();
        let report = verify_layer(&source, "base", started, Arc::new(AtomicBool::new(false)));
        assert_eq!(report.status, ReportStatus::BudgetExceeded);
        assert!(started.elapsed() < Duration::from_secs(2), "took {:?}", started.elapsed());
    }

    #[test]
    fn repeated_findings_are_counted_once_and_capped() {
        let finding = |subject: &str| finding("K", subject);
        let findings: Vec<_> = (0..10).flat_map(|i| [finding(&i.to_string()), finding(&i.to_string())]).collect();
        let (kept, distinct) = distinct_findings(findings, 3);
        assert_eq!(distinct, 10);
        assert_eq!(kept.iter().map(|f| f.subject.as_str()).collect::<Vec<_>>(), ["0", "1", "2"]);
    }

    #[test]
    fn service_verifies_requested_views_and_ignores_stale_versions() {
        let service = VerifyService::start();
        let version = |generation: u64, source: &str| SourceVersion {
            generation,
            source: Arc::from(source),
            layer_names: Arc::new(vec!["base".to_string()]),
        };
        let v1 = version(1, SPEC);
        let report = service.report_within(&v1, "base", Duration::from_secs(30)).expect("verified");
        assert_eq!(report.status, ReportStatus::Verified);
        assert!(service.cached_report(&v1, "base").is_some());

        let v2 = version(2, "layer base\nresource R { states { A } initial A }\n");
        assert!(service.report_within(&v2, "base", Duration::from_secs(30)).expect("verified").ok());
        assert!(service.cached_report(&v1, "base").is_none(), "an older version must not be served");
    }
}
