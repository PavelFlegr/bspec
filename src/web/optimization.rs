//! `/api/optimize`, off the DB thread.
//!
//! Optimizing means verifying every layer view twice (before and after the rewrite), which
//! for a large spec takes many seconds. Done on the single DB thread, as it once was, every
//! other request waited for it and got 503. Instead the connection thread prepares the
//! rewrite on its own, from a snapshot of the source, and the DB thread only applies the
//! result, provided the spec has not changed in the meantime.

use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use crate::ast::Spec;
use crate::db::{self, Db};
use crate::deep_stack::run_with_deep_stack;
use crate::optimize::{self, OptChange};
use crate::verify::VerifyFinding;

use super::verifier;

/// Total verification time an optimization may spend checking that its rewrite adds no
/// findings; a spec too large for that is not optimized.
pub const OPTIMIZE_VERIFY_BUDGET: Duration = Duration::from_secs(20);

/// A rewrite checked against `base_source`, ready to be stored if the DB still holds that.
pub struct PreparedOptimization {
    pub base_source: String,
    pub optimized: Spec,
    /// What the DB will render after storing `optimized`; the checks were made on this text.
    pub optimized_source: String,
    pub changes: Vec<OptChange>,
}

/// At most one optimization runs at a time: each keeps a core busy for up to
/// `OPTIMIZE_VERIFY_BUDGET`, and concurrent ones of the same spec would conflict anyway.
static OPTIMIZATION_RUNNING: AtomicBool = AtomicBool::new(false);

/// Why no optimization was prepared.
pub enum NotPrepared {
    /// Another optimization is running; nothing was done, so retrying is safe.
    Busy,
    /// The rewrite was refused (or could not be checked in time); the message says why.
    Rejected(String),
}

/// Optimizes `base_source` (the rendered spec of every layer named in `layer_names`) and
/// checks the result. `Ok(None)` means there is nothing to optimize.
pub fn prepare(base_source: &str, layer_names: &[String]) -> Result<Option<PreparedOptimization>, NotPrepared> {
    if OPTIMIZATION_RUNNING.swap(true, Ordering::SeqCst) {
        return Err(NotPrepared::Busy);
    }
    struct Release;
    impl Drop for Release {
        fn drop(&mut self) {
            OPTIMIZATION_RUNNING.store(false, Ordering::SeqCst);
        }
    }
    let _release = Release;
    let deadline = Instant::now() + OPTIMIZE_VERIFY_BUDGET;
    // Parsing and verifying recurse over the spec's nesting: give them the deep stack a
    // connection thread lacks.
    run_with_deep_stack(|| prepare_checked(base_source, layer_names, deadline)).map_err(NotPrepared::Rejected)
}

/// The rewrite is kept only if every flow keeps its meaning (`rewrite_problems`), every layer
/// still parses, resolves and passes sema, and no layer gains a finding it did not have.
fn prepare_checked(base_source: &str, layer_names: &[String], deadline: Instant) -> Result<Option<PreparedOptimization>, String> {
    let before = verify_all_layers(base_source, layer_names, deadline).map_err(|e| format!("cannot optimize: {}", e))?;
    let original = db::parse_source("db.bspec", base_source)?;
    let mut optimized = original.clone();
    let changes = optimize::optimize_spec(&mut optimized);
    if changes.is_empty() {
        return Ok(None);
    }
    // The verifier only sees what it reports; also refuse rewrites that change what a flow
    // does (an effect dropped, reordered or moved to another row, a lost lock).
    let problems = optimize::rewrite_problems(&original, &optimized);
    if let Some(problem) = problems.first() {
        return Err(format!(
            "optimization rejected: it changes the meaning of {} flow(s), e.g. {}",
            problems.len(),
            problem
        ));
    }
    let optimized_source = render_as_stored(&optimized)?;
    let after = verify_all_layers(&optimized_source, layer_names, deadline).map_err(|e| format!("optimization rejected: {}", e))?;
    for (layer, after_findings) in &after {
        let before_findings = before.iter().find(|(name, _)| name == layer).map_or(&[][..], |(_, f)| f.as_slice());
        if let Some(f) = optimize::findings_introduced(before_findings, after_findings).first() {
            return Err(format!(
                "optimization rejected: layer '{}' would gain [{}] {}: {}",
                layer, f.kind, f.subject, f.message
            ));
        }
    }
    Ok(Some(PreparedOptimization { base_source: base_source.to_string(), optimized, optimized_source, changes }))
}

/// The source the DB renders after storing `spec`, produced by storing it in a scratch DB.
fn render_as_stored(spec: &Spec) -> Result<String, String> {
    let scratch = Db::open(":memory:")?;
    scratch.replace_from_spec_if(spec, || Ok(()))?;
    scratch.render_all_bspec()
}

/// Findings per layer; an error if any layer fails to parse, resolve or pass sema, or the
/// verification does not finish by `deadline`.
fn verify_all_layers(source: &str, layer_names: &[String], deadline: Instant) -> Result<Vec<(String, Vec<VerifyFinding>)>, String> {
    layer_names
        .iter()
        .map(|layer| Ok((layer.clone(), verifier::all_findings_by(source, layer, deadline)?)))
        .collect()
}

/// Why a prepared optimization was not stored.
pub enum NotApplied {
    /// The spec changed while the optimization was prepared.
    SpecChanged,
    Failed(String),
}

/// Stores a prepared optimization, but only over the exact source it was prepared from: a
/// write that landed meanwhile must neither be lost nor be "optimized" unchecked. The
/// caller holds the write lock (`Db::begin_write`), so no other process can commit between
/// the comparison and the store.
pub fn apply(db: &Db, prepared: &PreparedOptimization) -> Result<(), NotApplied> {
    let current = db.render_all_bspec().map_err(NotApplied::Failed)?;
    if current != prepared.base_source {
        return Err(NotApplied::SpecChanged);
    }
    db.replace_from_spec_if(&prepared.optimized, || {
        if db.render_all_bspec()? == prepared.optimized_source {
            Ok(())
        } else {
            Err("internal error: the stored optimization differs from the checked one".to_string())
        }
    })
    .map_err(NotApplied::Failed)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A spec the optimizer rewrites (two adjacent transactions on the same row coalesce).
    const SOURCE: &str = "layer base\nresource R { states { A } initial A v: int }\n\
                          action F(r: R) { on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout on Ok {\n\
                          tx locks(r) { r.v = 1 }\n tx locks(r) { r.v = 2 }\n } }\n";

    fn stored(source: &str) -> Db {
        let db = Db::open(":memory:").unwrap();
        let spec = db::parse_source("t.bspec", source).unwrap();
        db.import_checked("t.bspec", &spec, || db::parse_source("t.bspec", source)).unwrap();
        db
    }

    /// The prepared rewrite is stored only over the source it was prepared from.
    #[test]
    fn a_rewrite_is_applied_only_to_the_spec_it_was_prepared_from() {
        let db = stored(SOURCE);
        let base = db.render_all_bspec().unwrap();
        let prepared = match prepare(&base, &["base".to_string()]) {
            Ok(Some(prepared)) => prepared,
            Ok(None) => panic!("nothing to optimize in:\n{}", base),
            Err(NotPrepared::Rejected(e)) => panic!("{}", e),
            Err(NotPrepared::Busy) => panic!("busy"),
        };

        db.execute("INSERT INTO rules (layer_id, name, body) SELECT id, 'Later', 'true' FROM layers", &[]).unwrap();
        assert!(matches!(apply(&db, &prepared), Err(NotApplied::SpecChanged)));
        assert!(db.render_all_bspec().unwrap().contains("rule Later"), "a concurrent write was lost");

        let db = stored(SOURCE);
        assert!(apply(&db, &prepared).is_ok());
        assert_eq!(db.render_all_bspec().unwrap(), prepared.optimized_source);
    }
}
