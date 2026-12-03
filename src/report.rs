//! Output of `bspec-rs check`: one report per verified layer view, as text or JSON.
//!
//! A multi-leaf spec is verified once per leaf view, and every view contains the shared
//! ancestor layers, so a finding an ancestor causes is found by every view. Each distinct
//! finding (same kind, source location, subject and message, about the same rule
//! declarations) is printed and counted once,
//! in the first view that finds it.

use crate::ast::{SrcLoc, Spec};
use crate::verify::{json_escape_str, VerifyFinding};
use std::collections::HashSet;
use std::fmt::Write as _;
use std::io::Write as _;

/// The verification result of one layer view.
pub struct ViewResult<'a> {
    /// The `--layer` (or leaf layer) this view was resolved for; `None` for the single view
    /// of a spec with at most one leaf.
    pub layer: Option<&'a str>,
    /// The entry file with the view annotation, e.g. `spec.bspec [layer=ops]`.
    pub display_name: &'a str,
    pub spec: &'a Spec,
    pub findings: Vec<VerifyFinding>,
}

/// A view's findings split into those first reported by this view and the number already
/// reported by an earlier view.
struct DedupedView<'v, 'a> {
    view: &'v ViewResult<'a>,
    new_findings: Vec<&'v VerifyFinding>,
    already_reported: usize,
}

/// Path of the file a location belongs to (the entry file or an imported one).
fn source_path<'s>(spec: &'s Spec, loc: SrcLoc) -> &'s str {
    spec.source_files.get(loc.file).map_or("", String::as_str)
}

/// Where a declaration is: (file path, line, column).
type DeclId<'s> = (&'s str, usize, usize);

/// What makes two views' findings the same finding: the same text at the same place, about
/// the same declarations. Rules are resolved per view, so `rule 'R'` in two leaf views may
/// name two different rules, and the same contradiction message may blame a shared rule for
/// two different rule sets; `context` tells those apart.
#[derive(PartialEq, Eq, Hash)]
struct FindingKey<'s> {
    kind: &'s str,
    file: &'s str,
    line: usize,
    col: usize,
    subject: &'s str,
    branch: Option<&'s str>,
    message: &'s str,
    context: Vec<DeclId<'s>>,
}

fn decl_id<'s>(spec: &'s Spec, loc: SrcLoc) -> DeclId<'s> {
    (source_path(spec, loc), loc.line, loc.col)
}

/// Names quoted as `rule '<name>'` in a finding message.
fn rule_names_in_message(message: &str) -> impl Iterator<Item = &str> {
    message.split("rule '").skip(1).filter_map(|rest| rest.split('\'').next())
}

/// The view's declarations a finding depends on, beyond its own location.
fn finding_context<'s>(spec: &'s Spec, finding: &VerifyFinding) -> Vec<DeclId<'s>> {
    let mut context: Vec<DeclId> = Vec::new();
    match finding.kind.as_str() {
        // A contradiction is a property of the rule set up to the blamed rule (or all of it).
        "RULE_CONTRADICTION" => {
            let blamed = rule_names_in_message(&finding.message).next();
            for rule in &spec.rules {
                context.push(decl_id(spec, rule.loc));
                if Some(rule.name.as_str()) == blamed {
                    break;
                }
            }
        }
        // Whether a permission is satisfiable depends on the rules and the action's permissions.
        "DEAD_PERMISSION" => {
            context.extend(spec.rules.iter().map(|r| decl_id(spec, r.loc)));
            context.extend(
                spec.permissions
                    .iter()
                    .filter(|p| p.action_name == finding.subject)
                    .map(|p| decl_id(spec, p.loc)),
            );
        }
        _ => {}
    }
    for name in finding.rule.as_deref().into_iter().chain(rule_names_in_message(&finding.message)) {
        context.extend(spec.rules.iter().filter(|r| r.name == name).map(|r| decl_id(spec, r.loc)));
    }
    context
}

fn dedupe_views<'v, 'a>(views: &'v [ViewResult<'a>]) -> Vec<DedupedView<'v, 'a>> {
    let mut seen: HashSet<FindingKey<'v>> = HashSet::new();
    views
        .iter()
        .map(|view| {
            let mut new_findings = Vec::new();
            let mut already_reported = 0;
            for f in &view.findings {
                let key = FindingKey {
                    kind: &f.kind,
                    file: source_path(view.spec, f.loc),
                    line: f.loc.line,
                    col: f.loc.col,
                    subject: &f.subject,
                    branch: f.branch.as_deref(),
                    message: &f.message,
                    context: finding_context(view.spec, f),
                };
                if seen.insert(key) {
                    new_findings.push(f);
                } else {
                    already_reported += 1;
                }
            }
            DedupedView { view, new_findings, already_reported }
        })
        .collect()
}

/// Prints the reports of all `views` and returns the exit status: 1 if any view has a
/// finding, else 0.
pub fn print_check_results(entry_path: &str, views: &[ViewResult], scope: usize, json: bool) -> i32 {
    let deduped = dedupe_views(views);
    let status = if deduped.iter().any(|d| !d.new_findings.is_empty()) { 1 } else { 0 };
    let text = if json {
        let reports: Vec<String> = deduped.iter().map(|d| json_view_report(entry_path, d, scope)).collect();
        // Several views (one per leaf layer) form one array of per-view reports.
        if reports.len() == 1 {
            format!("{}\n", reports[0])
        } else {
            format!("[\n{}\n]\n", reports.join(",\n"))
        }
    } else {
        deduped.iter().map(|d| text_view_report(d, scope)).collect()
    };
    write_stdout_or_exit(&text, status);
    status
}

fn text_view_report(d: &DedupedView, scope: usize) -> String {
    let view = d.view;
    let mut out = String::new();
    for f in &d.new_findings {
        // File 0 is the checked file, shown with its layer annotation; others are imports.
        let file = if f.loc.file == 0 { view.display_name } else { source_path(view.spec, f.loc) };
        let _ = writeln!(out, "[{}] {}:{}:{} ({})", f.kind, file, f.loc.line, f.loc.col, f.subject);
        let _ = writeln!(out, "  {}", f.message);
        if let Some(cx) = &f.counterexample_json {
            let _ = writeln!(out, "  Counterexample: {}", cx);
        }
        out.push('\n');
    }
    if view.findings.is_empty() {
        let _ = writeln!(
            out,
            "OK: {} verified cleanly (scope={}, rules={}, actions={}, events={})",
            view.display_name,
            scope,
            view.spec.rules.len(),
            view.spec.actions.len(),
            view.spec.events.len()
        );
    } else {
        let _ = match (d.new_findings.len(), d.already_reported) {
            (new, 0) => writeln!(out, "FAILED: {} finding(s) in {}", new, view.display_name),
            (0, repeated) => writeln!(
                out,
                "FAILED: {} finding(s) in {}, all already reported for an earlier layer view",
                repeated, view.display_name
            ),
            (new, repeated) => writeln!(
                out,
                "FAILED: {} finding(s) in {} (+{} already reported for an earlier layer view)",
                new, view.display_name, repeated
            ),
        };
    }
    out
}

/// `{"file":<entry path>,"layer":<name|null>,"scope":N,"findings":[...],"finding_count":N,
/// "already_reported":N}`. Each finding names its own `file`, since its line and column may
/// belong to an imported file.
fn json_view_report(entry_path: &str, d: &DedupedView, scope: usize) -> String {
    let findings: Vec<String> = d
        .new_findings
        .iter()
        .map(|f| {
            let mut obj = format!(
                "  {{\"kind\":{},\"subject\":{},\"file\":{},\"line\":{},\"col\":{},\"message\":{}",
                json_escape_str(&f.kind),
                json_escape_str(&f.subject),
                json_escape_str(source_path(d.view.spec, f.loc)),
                f.loc.line,
                f.loc.col,
                json_escape_str(&f.message)
            );
            if let Some(cx) = &f.counterexample_json {
                let _ = write!(obj, ",\"counterexample\":{}", cx);
            }
            obj.push('}');
            obj
        })
        .collect();
    format!(
        "{{\"file\":{},\"layer\":{},\"scope\":{},\"findings\":[\n{}\n],\"finding_count\":{},\"already_reported\":{}}}",
        json_escape_str(entry_path),
        json_layer(d.view.layer),
        scope,
        findings.join(",\n"),
        d.new_findings.len(),
        d.already_reported
    )
}

fn json_layer(layer: Option<&str>) -> String {
    layer.map_or_else(|| "null".to_string(), json_escape_str)
}

/// The `--json` report for a check that could not run (I/O, parse, layer or semantic
/// errors); same `file`/`layer` fields as a successful report.
pub fn json_error_report(entry_path: &str, layer: Option<&str>, scope: usize, errors: &[String]) -> String {
    let errors_json: Vec<String> = errors.iter().map(|e| json_escape_str(e)).collect();
    format!(
        "{{\"file\":{},\"layer\":{},\"scope\":{},\"errors\":[{}],\"findings\":[],\"finding_count\":0}}\n",
        json_escape_str(entry_path),
        json_layer(layer),
        scope,
        errors_json.join(",")
    )
}

/// Writes `text` to stdout. If stdout is closed early (`bspec-rs check ... | head`), stops
/// quietly with `status` instead of panicking on the broken pipe.
pub fn write_stdout_or_exit(text: &str, status: i32) {
    let mut stdout = std::io::stdout().lock();
    if stdout.write_all(text.as_bytes()).and_then(|_| stdout.flush()).is_err() {
        std::process::exit(status);
    }
}
