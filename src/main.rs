mod ast;
mod codegen_zig;
mod db;
mod deep_stack;
mod diff;
mod layers;
mod lexer;
mod openapi;
mod optimize;
mod parser;
mod report;
mod sema;
mod smt;
mod validate;
mod verify;
mod web;

use std::collections::{HashMap, HashSet};
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

/// `eprintln!` that ignores write errors. `eprintln!` panics (exit 101, and no JSON report
/// on stdout) when stderr is closed or full, e.g. `2>/dev/full` or a closed pipe; a
/// diagnostic that cannot be shown must not change the command's result.
macro_rules! eprintln_lossy {
    ($($arg:tt)*) => {{
        use std::io::Write as _;
        let _ = writeln!(std::io::stderr().lock(), $($arg)*);
    }};
}

fn print_usage() {
    eprintln_lossy!("Usage:");
    eprintln_lossy!("  bspec-rs check    [--layer <name>] [--json] [--scope 2-8] [--solver builtin|z3] <file1.bspec> [file2.bspec ...]");
    eprintln_lossy!("  bspec-rs compile  [--target zig] [--layer <name>] [--out <dir>] [--pkg <name>] [--force] [--solver builtin|z3] <file1.bspec> [...]");
    eprintln_lossy!("  bspec-rs import-openapi <spec.json|spec.yaml> --system <Name> [--out <file.bspec>]");
    eprintln_lossy!("  bspec-rs optimize [--layer <name>] [--out <file> | --in-place] [--solver builtin|z3] <file1.bspec> [file2.bspec ...]");
    eprintln_lossy!("  bspec-rs diff     [--layer <name>] [--solver builtin|z3] <old.bspec> <new.bspec>");
    eprintln_lossy!("  bspec-rs migrate  [--layer <name>] <old.bspec> <new.bspec> [--out <dir>]");
    eprintln_lossy!("  bspec-rs load     [--db bspec.db] <file1.bspec> [file2.bspec ...]");
    eprintln_lossy!("  bspec-rs serve    [--port 8080] [--db bspec.db]");
}

/// Exit status when a command could not run: usage, I/O, parse or semantic errors.
/// Status 1 is reserved for a result that needs attention (findings, breaking changes),
/// so scripts can tell "the spec has problems" from "the check did not happen".
const EXIT_ERROR: i32 = 2;

/// Reports a command-line usage error and exits with `EXIT_ERROR`. For `check --json` the
/// error is also printed as the usual JSON report on stdout (README contract), so a tool
/// reading stdout never gets empty output.
fn usage_error(msg: &str) -> ! {
    eprintln_lossy!("error: {}", msg);
    print_usage();
    if check_json_requested() {
        // The arguments did not parse, so no file, layer or scope was chosen: report the
        // empty path and the default scope in the usual error-report shape.
        const DEFAULT_SCOPE: usize = 3;
        let errors = [format!("error: {}", msg)];
        report::write_stdout_or_exit(&report::json_error_report("", None, DEFAULT_SCOPE, &errors), EXIT_ERROR);
    }
    process::exit(EXIT_ERROR);
}

/// Whether the command line is `check ... --json ...`. Scans the raw arguments because a
/// usage error can stop argument parsing before `--json` is reached.
fn check_json_requested() -> bool {
    let args: Vec<String> = env::args().skip(1).collect();
    let options = args.iter().take_while(|a| a.as_str() != END_OF_OPTIONS);
    args.first().is_some_and(|cmd| cmd == "check") && options.into_iter().any(|a| a == "--json")
}

/// Reports errors that stopped `check` and exits with `EXIT_ERROR`. In `--json` mode they
/// are also printed as a JSON report on stdout, so a tool reading stdout sees why there
/// are no findings instead of empty output.
fn exit_with_check_errors(file: &str, layer: Option<&str>, opts: verify::VerifyOptions, errors: &[String]) -> ! {
    for e in errors {
        eprintln_lossy!("{}", e);
    }
    if opts.json_mode {
        report::write_stdout_or_exit(&report::json_error_report(file, layer, opts.scope, errors), EXIT_ERROR);
    }
    process::exit(EXIT_ERROR);
}

/// Returns the value after the flag at `args[*i]` and advances `i` onto it. A value that
/// looks like a flag is a missing value (`check --layer --json f.bspec` must not verify a
/// layer named `--json`).
fn flag_value<'a>(args: &'a [String], i: &mut usize) -> &'a str {
    let flag = &args[*i];
    *i += 1;
    match args.get(*i) {
        Some(v) if !v.starts_with('-') => v,
        Some(v) => usage_error(&format!("missing value for {} (got the flag '{}')", flag, v)),
        None => usage_error(&format!("missing value for {}", flag)),
    }
}

/// `--solver builtin|z3` (or `BSPEC_SOLVER` for `serve`): which SMT solver answers every
/// query. Exits with `EXIT_ERROR` if z3 is asked for but cannot be found.
fn select_solver_or_exit(name: &str) {
    if let Err(e) = smt::z3::select_backend(name) {
        usage_error(&e);
    }
}

/// `--` ends the options: every later argument is a file path, even one starting with `-`.
const END_OF_OPTIONS: &str = "--";

fn load_file_recursive(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    spec: &mut ast::Spec,
) -> Result<(), String> {
    let canon = fs::canonicalize(path)
        .map_err(|e| format!("error: cannot open '{}': {}", path.display(), e))?;
    if !visited.insert(canon.clone()) {
        return Ok(());
    }
    let src = fs::read_to_string(&canon)
        .map_err(|e| format!("error: cannot read '{}': {}", path.display(), e))?;

    let prev_imports = spec.imports.len();
    parser::parse_into_spec(&path.to_string_lossy(), &src, spec)?;

    // Recursively load any newly discovered `import "..."` relative to this file's directory.
    let new_imports: Vec<String> = spec.imports[prev_imports..].to_vec();
    let base_dir = canon.parent().unwrap_or_else(|| Path::new("."));
    for imp in new_imports {
        let imp_path = base_dir.join(&imp);
        load_file_recursive(&imp_path, visited, spec)?;
    }
    Ok(())
}

/// Parses `path` (with imports); exits with the error on failure.
fn load_or_exit(path: &str) -> ast::Spec {
    let mut spec = ast::Spec::default();
    let mut visited = HashSet::new();
    if let Err(e) = load_file_recursive(Path::new(path), &mut visited, &mut spec) {
        eprintln_lossy!("{}", e);
        process::exit(EXIT_ERROR);
    }
    spec
}

/// Resolves an already-parsed `Spec` to the view of `layer` (only leaf if `None`); exits on error.
fn resolve_loaded_or_exit(path: &str, parsed: &ast::Spec, layer: Option<&str>) -> ast::Spec {
    let mut spec = parsed.clone();
    let mut errors = layers::resolve_layers(path, &mut spec, layer).err().unwrap_or_default();
    if errors.is_empty() {
        errors = sema::sema_check(path, &mut spec).err().unwrap_or_default();
    }
    if !errors.is_empty() {
        for e in errors {
            eprintln_lossy!("{}", e);
        }
        process::exit(EXIT_ERROR);
    }
    spec
}

/// Resolves a single target view (`target_layer` or the sole leaf view) and, when
/// `target_layer` is `None`, also sema-checks every inner layer view so broken ancestor
/// layers are caught consistently across `check`, `compile`, and `optimize`.
/// Returns `(pre_sema_view, sema_checked_view, target_layer_idx)` so callers that rewrite or
/// render AST headers (`optimize`) never inherit body-only calls/spawns synthesized by `sema`.
fn resolve_single_view_full_or_exit(
    path: &str,
    parsed: &ast::Spec,
    target_layer: Option<&str>,
) -> (ast::Spec, ast::Spec, usize) {
    let mut pre_sema = parsed.clone();
    let target_idx = match layers::resolve_layers(path, &mut pre_sema, target_layer) {
        Ok(idx) => idx,
        Err(errs) => {
            for e in errs {
                eprintln_lossy!("{}", e);
            }
            process::exit(EXIT_ERROR);
        }
    };
    let mut view_errors = ViewErrors::default();
    let mut view_idx = 0usize;
    if target_layer.is_none() {
        for inner in inner_layer_names(parsed) {
            let display_name = format!("{} [layer={}]", path, inner);
            if let Err(errs) = resolve_and_check_view(&display_name, parsed, Some(&inner)) {
                view_errors.add_view(view_idx, errs);
                view_idx += 1;
            }
        }
    }
    let mut checked = pre_sema.clone();
    if let Err(errs) = sema::sema_check(path, &mut checked) {
        view_errors.add_view(view_idx, errs);
    }
    let messages = view_errors.into_messages();
    if !messages.is_empty() {
        for e in messages {
            eprintln_lossy!("{}", e);
        }
        process::exit(EXIT_ERROR);
    }
    (pre_sema, checked, target_idx)
}

fn resolve_single_view_or_exit(path: &str, parsed: &ast::Spec, target_layer: Option<&str>) -> ast::Spec {
    resolve_single_view_full_or_exit(path, parsed, target_layer).1
}

/// Finds the `SubsystemDecl` belonging to `target_idx` (checking `target_idx` first, then
/// walking up `parent_idx` ancestors in the refinement chain, and finally falling back to an
/// unattached `layer_idx: None` subsystem, without ever leaking a sibling layer's subsystem).
fn subsystem_for_layer(spec: &ast::Spec, target_idx: usize) -> Option<&ast::SubsystemDecl> {
    let mut cur = Some(target_idx);
    for _ in 0..=spec.layers.len() {
        let Some(idx) = cur else { break };
        if let Some(sub) = spec.subsystems.iter().find(|s| s.layer_idx == Some(idx)) {
            return Some(sub);
        }
        cur = spec.layers.get(idx).and_then(|l| l.parent_idx);
    }
    spec.subsystems.iter().find(|s| s.layer_idx.is_none())
}

/// Names of the layers a spec declares (none for an unlayered spec).
fn explicit_layer_names(spec: &ast::Spec) -> Vec<String> {
    spec.layers.iter().filter(|l| !l.is_implicit).map(|l| l.name.clone()).collect()
}

/// The layers that tell a spec's views apart, for pairing views without `--layer`: none for an
/// unlayered spec, and none for a spec whose only layer is an explicit `layer default` (with no
/// parent), which composes exactly like the implicit `default` layer of an unlayered spec.
/// Writing or dropping that redundant line removes no layer.
fn layers_for_pairing(spec: &ast::Spec) -> Vec<String> {
    let layers = explicit_layer_names(spec);
    let lone_default = spec.layers.iter().all(|l| l.name == "default" && l.parent_name.is_none());
    if lone_default {
        Vec::new()
    } else {
        layers
    }
}

/// Whether a spec composes like an unlayered one (see `layers_for_pairing`).
fn is_unlayered(spec: &ast::Spec) -> bool {
    layers_for_pairing(spec).is_empty()
}

/// The layers a spec has, for telling which layers a diff removed: an unlayered spec has its
/// implicit `default` layer, so a layered old spec's parentless `layer default` is not removed
/// by dropping the layer lines.
fn layers_present(spec: &ast::Spec) -> Vec<String> {
    if is_unlayered(spec) {
        vec!["default".to_string()]
    } else {
        explicit_layer_names(spec)
    }
}

/// One comparison `diff` makes: a view of the old spec against a view of the new one. `None`
/// is the whole spec (an unlayered spec, or one with a single leaf).
struct ViewPair {
    old: Option<String>,
    new: Option<String>,
}

impl ViewPair {
    /// How the pair is shown next to a change whose text another view's change shares.
    fn label(&self) -> String {
        let side = |view: &Option<String>| view.as_ref().map_or("whole spec".to_string(), |l| format!("layer {}", l));
        if self.old == self.new {
            side(&self.old)
        } else {
            format!("old {} vs new {}", side(&self.old), side(&self.new))
        }
    }
}

/// A breaking change and the view pair it was found in.
struct ViewChange {
    change: diff::BreakingChange,
    view: String,
}

/// The view pairs to compare (and the old layers the new spec no longer has):
/// - with `--layer`, only that layer's view (an unlayered side is compared as a whole). When
///   only the old spec declares the layer, it was removed (no views to compare); when only the
///   new one does, its view is compared against the old view of its nearest ancestor the old
///   spec has (the whole old spec if none, and it is a single view), like a new leaf below;
/// - with an unlayered side, the whole of it against every leaf view of the other side, since
///   there is no layer to pair views by;
/// - otherwise every layer of the old spec against the same layer of the new spec, so a
///   removal in any layer is caught (not just in the deepest one), and every new leaf layer
///   against the old view of its nearest ancestor the old spec has, so what the new leaf
///   adds (a rule, say) is checked too.
fn diff_view_pairs(old_spec: &ast::Spec, new_spec: &ast::Spec, layer: Option<&str>) -> Result<(Vec<ViewPair>, Vec<String>), String> {
    if let Some(layer) = layer {
        return single_layer_view_pairs(old_spec, new_spec, layer);
    }
    let old_layers = layers_for_pairing(old_spec);
    let new_layers = layers_for_pairing(new_spec);

    if old_layers.is_empty() {
        let pairs = leaf_views(new_spec).into_iter().map(|new| ViewPair { old: None, new }).collect();
        return Ok((pairs, Vec::new()));
    }
    let new_present = layers_present(new_spec);
    let removed_layers: Vec<String> = old_layers.iter().filter(|l| !new_present.contains(l)).cloned().collect();
    if new_layers.is_empty() {
        let pairs = leaf_views(old_spec).into_iter().map(|old| ViewPair { old, new: None }).collect();
        return Ok((pairs, removed_layers));
    }

    let mut pairs: Vec<ViewPair> = old_layers
        .iter()
        .filter(|l| new_layers.contains(l))
        .map(|l| ViewPair { old: Some(l.clone()), new: Some(l.clone()) })
        .collect();
    for leaf in layers::leaf_layer_names(new_spec) {
        if old_layers.contains(&leaf) {
            continue;
        }
        // A layer tree the old spec has no part of has nothing old to break.
        if let Some(ancestor) = nearest_ancestor_in(new_spec, &leaf, &old_layers) {
            pairs.push(ViewPair { old: Some(ancestor), new: Some(leaf) });
        }
    }
    Ok((pairs, removed_layers))
}

/// Leaf views of a spec; the whole spec (`None`) when it has at most one leaf.
fn leaf_views(spec: &ast::Spec) -> Vec<Option<String>> {
    match layers::leaf_layer_names(spec) {
        leaves if leaves.len() > 1 => leaves.into_iter().map(Some).collect(),
        _ => vec![None],
    }
}

/// `diff_view_pairs` for `diff --layer <layer>`. A spec that composes like an unlayered one
/// (`is_unlayered`, also with an explicit parentless `layer default`) is compared as a whole
/// and declares only its `default` layer, so writing or dropping that line changes nothing.
fn single_layer_view_pairs(old_spec: &ast::Spec, new_spec: &ast::Spec, layer: &str) -> Result<(Vec<ViewPair>, Vec<String>), String> {
    let (old_unlayered, new_unlayered) = (is_unlayered(old_spec), is_unlayered(new_spec));
    let in_old = layers_present(old_spec).iter().any(|l| l == layer);
    let in_new = layers_present(new_spec).iter().any(|l| l == layer);
    // Like `check --layer`: a layer neither spec declares is an error, also when both specs
    // are unlayered.
    if !in_old && !in_new {
        return Err(format!("layer error: unknown layer '{}'", layer));
    }
    // An unlayered side has a view of every layer: the whole spec. A new unlayered spec has
    // only its `default` layer, though: an old layer it lacks is removed, as without `--layer`.
    let view_of = |unlayered: bool| (!unlayered).then(|| layer.to_string());
    let old_has_view = in_old || old_unlayered;
    let new_has_view = in_new || (new_unlayered && layer == "default");
    match (old_has_view, new_has_view) {
        // An unlayered old spec's `default` layer against a layered new spec that declares a
        // `default` layer of its own: compared against every leaf view of the new spec, as
        // when the new root has another name.
        (true, true) if old_unlayered && !new_unlayered && layer == "default" => {
            let pairs = leaf_views(new_spec).into_iter().map(|new| ViewPair { old: None, new }).collect();
            Ok((pairs, Vec::new()))
        }
        (true, true) => Ok((vec![ViewPair { old: view_of(old_unlayered), new: view_of(new_unlayered) }], Vec::new())),
        // An unlayered old spec's `default` layer: as without `--layer`, an unlayered spec has
        // no layers to remove, and is compared against every leaf view of the new spec.
        (true, false) if old_unlayered => {
            let pairs = leaf_views(new_spec).into_iter().map(|new| ViewPair { old: None, new }).collect();
            Ok((pairs, Vec::new()))
        }
        // A new unlayered spec dropped the layer: as without `--layer`, it is removed, and
        // its view is compared against the whole new spec.
        (true, false) if new_unlayered => Ok((vec![ViewPair { old: view_of(old_unlayered), new: None }], vec![layer.to_string()])),
        // Only the old spec declares it: the layer and everything only it declared is gone.
        (true, false) => Ok((Vec::new(), vec![layer.to_string()])),
        // A new unlayered spec's `default` layer the layered old spec lacks: as without
        // `--layer`, the whole new spec is compared against every leaf view of the old one.
        (false, _) if new_unlayered => {
            let pairs = leaf_views(old_spec).into_iter().map(|old| ViewPair { old, new: None }).collect();
            Ok((pairs, Vec::new()))
        }
        // Only the new spec declares it: what it adds is checked against what the old spec
        // promised at its nearest ancestor, as for a new leaf without `--layer`.
        (false, _) => {
            let old_view = match nearest_ancestor_in(new_spec, layer, &layers_for_pairing(old_spec)) {
                Some(ancestor) => Some(Some(ancestor)),
                None => match leaf_views(old_spec).as_slice() {
                    [whole] => Some(whole.clone()),
                    // Several leaves and none of them related: nothing old to break.
                    _ => None,
                },
            };
            let pairs = old_view.map(|old| ViewPair { old, new: Some(layer.to_string()) });
            Ok((pairs.into_iter().collect(), Vec::new()))
        }
    }
}

/// The nearest proper ancestor of `layer` in `spec` that is one of `candidates`.
fn nearest_ancestor_in(spec: &ast::Spec, layer: &str, candidates: &[String]) -> Option<String> {
    let parent_of = |name: &str| spec.layers.iter().find(|l| l.name == name).and_then(|l| l.parent_name.clone());
    let mut current = parent_of(layer);
    // An acyclic chain has fewer steps than layers (a cycle is reported when resolving).
    for _ in 0..spec.layers.len() {
        let name = current?;
        if candidates.contains(&name) {
            return Some(name);
        }
        current = parent_of(&name);
    }
    None
}

/// Where the declarations a change is about come from in one view: the item named by the
/// change's subject (`T`, `Pay.F`, `R`), or the resource of `Account.state`-style subjects,
/// with the refinements that changed it, every `system` line of a system (a lower layer's
/// `system Vendor in InternalSystem` is its own edit), and for a permission change every
/// permission of the action (each leaf's own `permission P on F` is its own edit). Empty when
/// the view has no such item.
fn change_origin(spec: &ast::Spec, change: &diff::BreakingChange) -> Vec<ast::SrcLoc> {
    let named = |name: &str| -> Vec<ast::SrcLoc> {
        if let Some(r) = spec.resources.iter().find(|r| r.name == name) {
            return std::iter::once(r.loc).chain(r.refined_at.iter().copied()).collect();
        }
        if let Some(a) = spec.actions.iter().find(|a| a.name == name) {
            return std::iter::once(a.loc).chain(a.refined_at.iter().copied()).collect();
        }
        if let Some(s) = spec.systems.iter().find(|s| s.name == name) {
            return std::iter::once(s.loc).chain(s.redeclared_at.iter().copied()).collect();
        }
        let other = spec.events.iter().filter(|e| e.name == name).map(|e| e.loc)
            .chain(spec.rules.iter().filter(|r| r.name == name).map(|r| r.loc))
            .chain(spec.liveness.iter().filter(|l| l.name == name).map(|l| l.loc))
            .chain(spec.relations.iter().filter(|r| r.name == name).map(|r| r.loc))
            .chain(spec.groups.iter().filter(|g| g.name == name).map(|g| g.loc));
        other.collect()
    };
    let subject = change.subject.as_str();
    let mut origin = named(subject);
    if origin.is_empty() {
        if let Some((owner, _)) = subject.split_once('.') {
            origin = named(owner);
        }
    }
    if change.kind == "BREAKING_TIGHTENED_PERMISSION" {
        origin.extend(spec.permissions.iter().filter(|p| p.action_name == subject).map(|p| p.loc));
    }
    origin
}

/// Diffs the old spec against the new one over the view pairs of `diff_view_pairs`. A change
/// found in several views (an ancestor's change shows up in every descendant view) is
/// reported once; changes with the same text about different declarations (each leaf removing
/// its own `T`) are reported separately.
fn diff_views(old_path: &str, new_path: &str, layer: Option<&str>) -> Vec<ViewChange> {
    let old_parsed = load_or_exit(old_path);
    let new_parsed = load_or_exit(new_path);
    let (pairs, removed_layers) = match diff_view_pairs(&old_parsed, &new_parsed, layer) {
        Ok(found) => found,
        Err(e) => {
            eprintln_lossy!("{}: {}", new_path, e);
            process::exit(EXIT_ERROR);
        }
    };
    let mut changes: Vec<ViewChange> = removed_layers
        .iter()
        .map(|layer| ViewChange {
            change: diff::BreakingChange {
                kind: "BREAKING_REMOVED_LAYER",
                subject: layer.clone(),
                message: format!("Layer '{}' was removed.", layer),
            },
            view: format!("layer {}", layer),
        })
        .collect();
    type Origin = (Vec<(usize, usize, usize)>, Vec<(usize, usize, usize)>);
    let mut seen: Vec<(diff::BreakingChange, Origin)> = Vec::new();
    let loc_key = |locs: Vec<ast::SrcLoc>| locs.into_iter().map(|l| (l.file, l.line, l.col)).collect::<Vec<_>>();
    let mut old_cache: HashMap<Option<String>, ast::Spec> = HashMap::new();
    let mut new_cache: HashMap<Option<String>, ast::Spec> = HashMap::new();
    for pair in pairs {
        let old_spec = old_cache
            .entry(pair.old.clone())
            .or_insert_with(|| resolve_loaded_or_exit(old_path, &old_parsed, pair.old.as_deref()));
        let new_spec = new_cache
            .entry(pair.new.clone())
            .or_insert_with(|| resolve_loaded_or_exit(new_path, &new_parsed, pair.new.as_deref()));
        for c in diff::diff_specs(old_spec, new_spec) {
            let origin = (loc_key(change_origin(old_spec, &c)), loc_key(change_origin(new_spec, &c)));
            if !seen.iter().any(|(seen_change, seen_origin)| seen_change == &c && seen_origin == &origin) {
                changes.push(ViewChange { change: c.clone(), view: pair.label() });
                seen.push((c, origin));
            }
        }
    }
    changes
}

/// The findings `optimize` compares before and after a rewrite.
fn verify_for_optimize(label: &str, spec: &ast::Spec) -> Vec<verify::VerifyFinding> {
    verify::verify_spec_collect(label, spec, verify::VerifyOptions { scope: 3, json_mode: false })
}

/// Checks an optimized view (`opt_pre_sema` vs `orig_pre_sema`, both prior to `sema_check`
/// header synthesis) and returns its verification findings, exiting 1 if semantic checks fail
/// or if the rewrite alters a flow's meaning.
fn check_rewritten_view(
    label: &str,
    orig_pre_sema: &ast::Spec,
    opt_pre_sema: &ast::Spec,
) -> Vec<verify::VerifyFinding> {
    let mut opt_checked = opt_pre_sema.clone();
    if let Err(errs) = sema::sema_check(label, &mut opt_checked) {
        eprintln_lossy!("error: optimization rejected: the rewritten spec fails semantic checks:");
        for e in errs {
            eprintln_lossy!("  {}", e);
        }
        process::exit(1);
    }
    // The verifier only sees what it reports; also refuse rewrites that change what a flow
    // does (an effect dropped, reordered or moved to another row, a lost lock).
    let problems = optimize::rewrite_problems(orig_pre_sema, opt_pre_sema);
    if !problems.is_empty() {
        eprintln_lossy!("error: optimization rejected: it changes the meaning of {} flow(s):", problems.len());
        for p in problems {
            eprintln_lossy!("  {}", p);
        }
        process::exit(1);
    }
    verify_for_optimize(label, &opt_checked)
}

fn main() {
    // Every command parses and checks specs recursively; give it a stack deep enough for
    // the parser's maximum nesting (the web server's request handling inherits it too).
    deep_stack::run_with_deep_stack(run_command);
}

fn run_command() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        print_usage();
        process::exit(2);
    }

    if args[1] == "import-openapi" {
        let mut system_name: Option<String> = None;
        let mut out_path: Option<String> = None;
        let mut paths: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--system" => system_name = Some(flag_value(&args, &mut i).to_string()),
                "--out" => out_path = Some(flag_value(&args, &mut i).to_string()),
                END_OF_OPTIONS => {
                    paths.extend(args[i + 1..].iter().cloned());
                    break;
                }
                flag if flag.starts_with('-') => {
                    usage_error(&format!("unknown import-openapi argument '{}'", flag))
                }
                p => paths.push(p.to_string()),
            }
            i += 1;
        }
        let sp = match paths.as_slice() {
            [p] => p.clone(),
            [] => usage_error("missing OpenAPI spec path"),
            _ => usage_error("import-openapi takes exactly one OpenAPI spec path"),
        };
        let sys = system_name.unwrap_or_else(|| usage_error("missing --system <Name>"));
        match openapi::import_openapi_to_bspec(Path::new(&sp), &sys) {
            Ok(bspec_src) => {
                if let Some(op) = out_path {
                    if let Err(e) = fs::write(&op, &bspec_src) {
                        eprintln_lossy!("error: failed to write '{}': {}", op, e);
                        process::exit(EXIT_ERROR);
                    }
                    report::write_stdout_or_exit(&format!("Imported {} -> {} (system={})\n", sp, op, sys), 0);
                } else {
                    report::write_stdout_or_exit(&bspec_src, 0);
                }
            }
            Err(e) => {
                eprintln_lossy!("error: {}", e);
                process::exit(EXIT_ERROR);
            }
        }
        return;
    }

    if args[1] == "compile" {
        let mut target = "zig".to_string();
        let mut target_layer: Option<String> = None;
        let mut out_dir = "generated".to_string();
        let mut pkg_name: Option<String> = None;
        let mut force = false;
        // Last `--solver` wins, like every other flag; applied once after parsing.
        let mut solver: Option<String> = None;
        let mut paths: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--target" => target = flag_value(&args, &mut i).to_string(),
                "--layer" => target_layer = Some(flag_value(&args, &mut i).to_string()),
                "--out" => out_dir = flag_value(&args, &mut i).to_string(),
                "--pkg" => pkg_name = Some(flag_value(&args, &mut i).to_string()),
                "--solver" => solver = Some(flag_value(&args, &mut i).to_string()),
                "--force" => force = true,
                END_OF_OPTIONS => {
                    paths.extend(args[i + 1..].iter().cloned());
                    break;
                }
                flag if flag.starts_with('-') => usage_error(&format!("unknown compile argument '{}'", flag)),
                p => paths.push(p.to_string()),
            }
            i += 1;
        }
        if let Some(name) = &solver {
            select_solver_or_exit(name);
        }
        if paths.is_empty() {
            usage_error("no .bspec files given");
        }
        if target != "zig" {
            usage_error(&format!("unsupported target '{}' (supported: zig)", target));
        }
        let mut raw_spec = ast::Spec::default();
        let mut visited = HashSet::new();
        for p in &paths {
            if let Err(e) = load_file_recursive(Path::new(p), &mut visited, &mut raw_spec) {
                eprintln_lossy!("{}", e);
                process::exit(EXIT_ERROR);
            }
        }
        let label = paths[0].clone();
        let (_, spec, target_idx) =
            resolve_single_view_full_or_exit(&label, &raw_spec, target_layer.as_deref());
        let findings = verify::verify_spec_collect(
            &label,
            &spec,
            verify::VerifyOptions { scope: 3, json_mode: false },
        );
        if !findings.is_empty() && !force {
            eprintln_lossy!(
                "error: refusing to compile '{}' with {} verification finding(s) (pass --force to override):",
                label,
                findings.len()
            );
            for f in &findings {
                eprintln_lossy!("  [{}] {}: {}", f.kind, f.subject, f.message);
            }
            process::exit(1);
        }
        let pkg = pkg_name
            .or_else(|| subsystem_for_layer(&spec, target_idx).map(|s| s.name.clone()))
            .unwrap_or_else(|| "bspecgen".to_string());
        let compiled_files =
            codegen_zig::compile_to_zig(&spec, Path::new(&out_dir), &pkg).map(|r| r.files);
        match compiled_files {
            Ok(files) => {
                let mut out = format!(
                    "Compiled {} -> {} ({} files, target={}, pkg={})\n",
                    label,
                    out_dir,
                    files.len(),
                    target,
                    pkg.to_lowercase()
                );
                for f in files {
                    let _ = writeln!(out, "  {}", f);
                }
                report::write_stdout_or_exit(&out, 0);
            }
            Err(e) => {
                eprintln_lossy!("error: {}", e);
                process::exit(EXIT_ERROR);
            }
        }
        return;
    }

    if args[1] == "migrate" {
        let mut target_layer: Option<String> = None;
        let mut out_file: Option<String> = None;
        let mut positional: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--layer" => target_layer = Some(flag_value(&args, &mut i).to_string()),
                "--out" => out_file = Some(flag_value(&args, &mut i).to_string()),
                END_OF_OPTIONS => {
                    positional.extend(args[i + 1..].iter().cloned());
                    break;
                }
                flag if flag.starts_with('-') => usage_error(&format!("unknown migrate argument '{}'", flag)),
                p => positional.push(p.to_string()),
            }
            i += 1;
        }
        let [old_path, new_path] = positional.as_slice() else {
            usage_error("migrate takes exactly two files: <old.bspec> <new.bspec>");
        };
        let old_parsed = load_or_exit(old_path);
        let new_parsed = load_or_exit(new_path);
        let (old_spec, new_spec) = resolve_migrate_views_or_exit(
            old_path,
            &old_parsed,
            new_path,
            &new_parsed,
            target_layer.as_deref(),
        );
        let mig = diff::generate_migration_sql(&old_spec, &new_spec);
        if let Some(ref dir) = out_file {
            let out_path = Path::new(dir);
            if let Err(e) = fs::create_dir_all(out_path) {
                eprintln_lossy!("error: failed to create '{}': {}", dir, e);
                process::exit(EXIT_ERROR);
            }
            for (fname, content) in [
                ("01_expand.sql", &mig.expand_sql),
                ("02_backfill.sql", &mig.backfill_sql),
                ("03_contract.sql", &mig.contract_sql),
            ] {
                let fp = out_path.join(fname);
                if let Err(e) = fs::write(&fp, content) {
                    eprintln_lossy!("error: failed to write '{}': {}", fp.display(), e);
                    process::exit(EXIT_ERROR);
                }
            }
            let mut out = format!(
                "Wrote 3-stage zero-downtime migration to {}/ (expand={}, backfill={}, contract={})\n",
                dir, mig.expand_ops, mig.backfill_ops, mig.contract_ops
            );
            for fname in ["01_expand.sql", "02_backfill.sql", "03_contract.sql"] {
                let _ = writeln!(out, "  {}/{}", dir, fname);
            }
            report::write_stdout_or_exit(&out, 0);
        } else {
            report::write_stdout_or_exit(
                &format!("{}\n{}\n{}\n", mig.expand_sql, mig.backfill_sql, mig.contract_sql),
                0,
            );
            eprintln_lossy!(
                "-- 3-stage plan: expand={} op(s), backfill={} op(s), contract={} op(s)",
                mig.expand_ops, mig.backfill_ops, mig.contract_ops
            );
        }
        return;
    }

    if args[1] == "diff" {
        let mut target_layer: Option<String> = None;
        // Last `--solver` wins, like every other flag; applied once after parsing.
        let mut solver: Option<String> = None;
        let mut paths: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--layer" => target_layer = Some(flag_value(&args, &mut i).to_string()),
                "--solver" => solver = Some(flag_value(&args, &mut i).to_string()),
                END_OF_OPTIONS => {
                    paths.extend(args[i + 1..].iter().cloned());
                    break;
                }
                flag if flag.starts_with('-') => usage_error(&format!("unknown diff argument '{}'", flag)),
                p => paths.push(p.to_string()),
            }
            i += 1;
        }
        if let Some(name) = &solver {
            select_solver_or_exit(name);
        }
        let [old_path, new_path] = paths.as_slice() else {
            usage_error("diff takes exactly two files: <old.bspec> <new.bspec>");
        };
        let changes = diff_views(old_path, new_path, target_layer.as_deref());
        if changes.is_empty() {
            report::write_stdout_or_exit(&format!("OK: no breaking changes between '{}' and '{}'\n", old_path, new_path), 0);
            return;
        }
        let mut out = String::new();
        for c in &changes {
            let ch = &c.change;
            let _ = write!(out, "[{}] ({}) {}", ch.kind, ch.subject, ch.message);
            // Same text about different declarations (each leaf's own `T`): say which view.
            if changes.iter().filter(|other| &other.change == ch).count() > 1 {
                let _ = write!(out, " [{}]", c.view);
            }
            out.push('\n');
        }
        let _ = writeln!(out, "\nBREAKING: {} breaking change(s) detected.", changes.len());
        report::write_stdout_or_exit(&out, 1);
        process::exit(1);
    }

    if args[1] == "optimize" {
        let mut target_layer: Option<String> = None;
        let mut out_file: Option<String> = None;
        let mut in_place = false;
        // Last `--solver` wins, like every other flag; applied once after parsing.
        let mut solver: Option<String> = None;
        let mut paths: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--layer" => target_layer = Some(flag_value(&args, &mut i).to_string()),
                "--out" => out_file = Some(flag_value(&args, &mut i).to_string()),
                "--in-place" => in_place = true,
                "--solver" => solver = Some(flag_value(&args, &mut i).to_string()),
                END_OF_OPTIONS => {
                    paths.extend(args[i + 1..].iter().cloned());
                    break;
                }
                flag if flag.starts_with('-') => usage_error(&format!("unknown optimize argument '{}'", flag)),
                p => paths.push(p.to_string()),
            }
            i += 1;
        }
        if out_file.is_some() && in_place {
            usage_error("cannot combine --out and --in-place");
        }
        if let Some(name) = &solver {
            select_solver_or_exit(name);
        }
        if paths.is_empty() {
            usage_error("no .bspec files given");
        }
        if in_place && paths.len() > 1 {
            usage_error("--in-place requires a single .bspec file (use --out <file> for multi-file specs)");
        }
        let mut raw_spec = ast::Spec::default();
        let mut visited = HashSet::new();
        for p in &paths {
            if let Err(e) = load_file_recursive(Path::new(p), &mut visited, &mut raw_spec) {
                eprintln_lossy!("{}", e);
                process::exit(EXIT_ERROR);
            }
        }
        if in_place && !raw_spec.imports.is_empty() {
            usage_error("--in-place cannot be used on a spec with `import` statements (use --out <file>)");
        }
        let label = paths[0].clone();
        let (orig_pre_sema, orig_checked, target_idx) =
            resolve_single_view_full_or_exit(&label, &raw_spec, target_layer.as_deref());

        let (before, changes, after, rendered_candidate) = if target_layer.is_some() {
            let mut opt_pre_sema = orig_pre_sema.clone();
            let (before, changes, after) = std::thread::scope(|scope| {
                let original_findings = std::thread::Builder::new()
                    .name("bspec-verify-original".to_string())
                    .stack_size(deep_stack::PIPELINE_STACK_BYTES)
                    .spawn_scoped(scope, || verify_for_optimize(&label, &orig_checked))
                    .expect("failed to spawn the verifier thread");
                let changes = optimize::optimize_spec(&mut opt_pre_sema);
                let unchanged = changes.is_empty() && opt_pre_sema == orig_pre_sema;
                let after = if unchanged {
                    None
                } else {
                    Some(check_rewritten_view(&label, &orig_pre_sema, &opt_pre_sema))
                };
                let before = original_findings
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
                let after = after.unwrap_or_else(|| before.clone());
                (before, changes, after)
            });
            let introduced = optimize::findings_introduced(&before, &after);
            if !introduced.is_empty() {
                eprintln_lossy!(
                    "error: optimization rejected: it introduces {} new finding(s):",
                    introduced.len()
                );
                for f in introduced {
                    eprintln_lossy!("  [{}] {}: {}", f.kind, f.subject, f.message);
                }
                process::exit(1);
            }
            (before, changes, after, OptRenderSource::FlattenedView(opt_pre_sema, target_idx))
        } else {
            let inner_layers = inner_layer_names(&raw_spec);
            let mut raw_opt = raw_spec.clone();
            let (before, changes, after, inner_before_map) = std::thread::scope(|scope| {
                let original_findings = std::thread::Builder::new()
                    .name("bspec-verify-original".to_string())
                    .stack_size(deep_stack::PIPELINE_STACK_BYTES)
                    .spawn_scoped(scope, || verify_for_optimize(&label, &orig_checked))
                    .expect("failed to spawn the verifier thread");
                let changes = optimize::optimize_spec(&mut raw_opt);
                let unchanged = changes.is_empty() && raw_opt == raw_spec;
                let mut inner_before_map: HashMap<String, Vec<verify::VerifyFinding>> = HashMap::new();
                let after = if unchanged {
                    None
                } else {
                    let raw_problems = optimize::rewrite_problems(&raw_spec, &raw_opt);
                    if !raw_problems.is_empty() {
                        eprintln_lossy!(
                            "error: optimization rejected: it changes the meaning of {} flow(s):",
                            raw_problems.len()
                        );
                        for p in raw_problems {
                            eprintln_lossy!("  {}", p);
                        }
                        process::exit(1);
                    }
                    for inner in &inner_layers {
                        let inner_label = format!("{} [layer={}]", label, inner);
                        let mut orig_inner_pre = raw_spec.clone();
                        layers::resolve_layers(&inner_label, &mut orig_inner_pre, Some(inner))
                            .expect("inner layer already validated");
                        let mut orig_inner_checked = orig_inner_pre.clone();
                        sema::sema_check(&inner_label, &mut orig_inner_checked)
                            .expect("inner layer already sema-checked");
                        let inner_before = verify_for_optimize(&inner_label, &orig_inner_checked);

                        let mut opt_inner_pre = raw_opt.clone();
                        if let Err(errs) = layers::resolve_layers(&inner_label, &mut opt_inner_pre, Some(inner)) {
                            eprintln_lossy!(
                                "error: optimization rejected: rewritten inner layer '{}' fails layer resolution:",
                                inner
                            );
                            for e in errs {
                                eprintln_lossy!("  {}", e);
                            }
                            process::exit(1);
                        }
                        let inner_after = check_rewritten_view(&inner_label, &orig_inner_pre, &opt_inner_pre);
                        let inner_intro = optimize::findings_introduced(&inner_before, &inner_after);
                        if !inner_intro.is_empty() {
                            eprintln_lossy!(
                                "error: optimization rejected: it introduces {} new finding(s) in inner layer '{}':",
                                inner_intro.len(),
                                inner
                            );
                            for f in inner_intro {
                                eprintln_lossy!("  [{}] {}: {}", f.kind, f.subject, f.message);
                            }
                            process::exit(1);
                        }
                        inner_before_map.insert(inner.clone(), inner_before);
                    }

                    let mut opt_leaf_pre = raw_opt.clone();
                    if let Err(errs) = layers::resolve_layers(&label, &mut opt_leaf_pre, None) {
                        eprintln_lossy!("error: optimization rejected: rewritten spec fails layer resolution:");
                        for e in errs {
                            eprintln_lossy!("  {}", e);
                        }
                        process::exit(1);
                    }
                    Some(check_rewritten_view(&label, &orig_pre_sema, &opt_leaf_pre))
                };
                let before = original_findings
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
                let after = after.unwrap_or_else(|| before.clone());
                (before, changes, after, inner_before_map)
            });
            let introduced = optimize::findings_introduced(&before, &after);
            if !introduced.is_empty() {
                eprintln_lossy!(
                    "error: optimization rejected: it introduces {} new finding(s):",
                    introduced.len()
                );
                for f in introduced {
                    eprintln_lossy!("  [{}] {}: {}", f.kind, f.subject, f.message);
                }
                process::exit(1);
            }
            (before, changes, after, OptRenderSource::MultiLayer(raw_opt, inner_before_map))
        };

        if let Some(dest) = out_file.as_deref().or_else(|| in_place.then_some(label.as_str())) {
            let skip_in_place_write = in_place && changes.is_empty() && target_layer.is_none();
            if !skip_in_place_write {
                let rendered = render_optimized_spec_or_exit(
                    &label,
                    &raw_spec,
                    rendered_candidate,
                    target_layer.as_deref(),
                    &before,
                );
                if let Err(e) = fs::write(dest, &rendered) {
                    eprintln_lossy!("error: failed to write '{}': {}", dest, e);
                    process::exit(EXIT_ERROR);
                }
            }
        }

        let status = if after.is_empty() { 0 } else { 1 };
        let mut out = format!(
            "Optimized {}: {} change(s), findings {} -> {}\n",
            label,
            changes.len(),
            before.len(),
            after.len()
        );
        for c in &changes {
            let _ = writeln!(out, "  [{}] {} — {}", c.pass, c.target, c.description);
        }
        if !after.is_empty() {
            let _ = writeln!(out, "\nRemaining findings ({}):", after.len());
            for f in &after {
                let _ = writeln!(out, "  [{}] {}: {}", f.kind, f.subject, f.message);
            }
        }
        report::write_stdout_or_exit(&out, status);
        process::exit(status);
    }

    if args[1] == "load" {
        let mut db_path = "bspec.db".to_string();
        let mut paths: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--db" => db_path = flag_value(&args, &mut i).to_string(),
                END_OF_OPTIONS => {
                    paths.extend(args[i + 1..].iter().cloned());
                    break;
                }
                flag if flag.starts_with('-') => usage_error(&format!("unknown load argument '{}'", flag)),
                p => paths.push(p.to_string()),
            }
            i += 1;
        }
        if paths.is_empty() {
            usage_error("no .bspec files given");
        }
        let mut spec = ast::Spec::default();
        let mut visited = HashSet::new();
        for p in &paths {
            if let Err(e) = load_file_recursive(Path::new(p), &mut visited, &mut spec) {
                eprintln_lossy!("{}", e);
                process::exit(EXIT_ERROR);
            }
        }
        let database = match db::Db::open(&db_path) {
            Ok(d) => d,
            Err(e) => {
                eprintln_lossy!("error: {}", e);
                process::exit(EXIT_ERROR);
            }
        };
        let parse_fresh = || Ok(spec.clone());
        if let Err(e) = database.import_checked(&paths[0], &spec, parse_fresh) {
            eprintln_lossy!("error: failed to load spec into '{}': {}", db_path, e);
            process::exit(EXIT_ERROR);
        }
        // Count what was actually stored (an unlayered spec is stored as one 'default' layer).
        let layer_count = match database.load_layers() {
            Ok(layers) => layers.len(),
            Err(e) => {
                eprintln_lossy!("error: {}", e);
                process::exit(EXIT_ERROR);
            }
        };
        let summary = format!(
            "Loaded {} layer(s), {} system(s), {} resource(s), {} action(s), {} event(s) into {}\n",
            layer_count,
            spec.systems.len(),
            spec.resources.len(),
            spec.actions.len(),
            spec.events.len(),
            db_path
        );
        report::write_stdout_or_exit(&summary, 0);
        return;
    }

    if args[1] == "serve" {
        let mut port: u16 = 8080;
        let mut db_path = "bspec.db".to_string();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--port" => {
                    let value = flag_value(&args, &mut i);
                    port = value
                        .parse()
                        .unwrap_or_else(|_| usage_error(&format!("invalid --port '{}' (expected 0-65535; 0 picks a free port)", value)));
                }
                "--db" => db_path = flag_value(&args, &mut i).to_string(),
                other => usage_error(&format!("unknown serve argument '{}'", other)),
            }
            i += 1;
        }
        if let Ok(solver) = env::var("BSPEC_SOLVER") {
            select_solver_or_exit(&solver);
        }
        if let Err(e) = web::run_server(&db_path, port) {
            eprintln_lossy!("error: {}", e);
            process::exit(EXIT_ERROR);
        }
        return;
    }

    if args.len() < 3 || args[1] != "check" {
        print_usage();
        process::exit(2);
    }

    let mut opts = verify::VerifyOptions {
        scope: 3,
        json_mode: false,
    };
    let mut target_layer: Option<String> = None;
    // Last `--solver` wins, like every other flag; applied once after parsing.
    let mut solver: Option<String> = None;
    let mut paths: Vec<String> = Vec::new();

    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => opts.json_mode = true,
            "--layer" => target_layer = Some(flag_value(&args, &mut i).to_string()),
            "--solver" => solver = Some(flag_value(&args, &mut i).to_string()),
            "--scope" => {
                let value = flag_value(&args, &mut i);
                opts.scope = match value.parse() {
                    Ok(n) if (2..=8).contains(&n) => n,
                    _ => usage_error(&format!("invalid --scope '{}' (expected an integer from 2 to 8)", value)),
                };
            }
            END_OF_OPTIONS => {
                paths.extend(args[i + 1..].iter().cloned());
                break;
            }
            flag if flag.starts_with('-') => usage_error(&format!("unknown flag '{}'", flag)),
            p => paths.push(p.to_string()),
        }
        i += 1;
    }
    if let Some(name) = &solver {
        select_solver_or_exit(name);
    }

    if paths.is_empty() {
        usage_error("no .bspec files given");
    }

    let mut spec = ast::Spec::default();
    let mut visited = HashSet::new();
    for p in &paths {
        if let Err(e) = load_file_recursive(Path::new(p), &mut visited, &mut spec) {
            exit_with_check_errors(&paths[0], target_layer.as_deref(), opts, &[e]);
        }
    }

    let views = check_views(&spec, target_layer.as_deref());
    let inner_layers = if target_layer.is_none() { inner_layer_names(&spec) } else { Vec::new() };
    let resolved = resolve_views_or_exit(&paths[0], &spec, &inner_layers, &views, target_layer.as_deref(), opts);
    let results: Vec<report::ViewResult> = views
        .iter()
        .zip(&resolved)
        .map(|(layer, (display_name, view_spec))| report::ViewResult {
            layer: layer.as_deref(),
            display_name,
            spec: view_spec,
            findings: verify::verify_spec_collect(display_name, view_spec, opts),
        })
        .collect();
    let status = report::print_check_results(&paths[0], &results, opts.scope.clamp(2, 8), opts.json_mode);
    process::exit(status);
}

/// Resolves the `(old_spec, new_spec)` pair for `bspec-rs migrate [--layer <L>]`, resolving a
/// side that lacks `<L>` at `<L>`'s nearest ancestor in that side (matching `diff --layer <L>`).
fn resolve_migrate_views_or_exit(
    old_path: &str,
    old_parsed: &ast::Spec,
    new_path: &str,
    new_parsed: &ast::Spec,
    target_layer: Option<&str>,
) -> (ast::Spec, ast::Spec) {
    let Some(layer) = target_layer else {
        let old_spec = resolve_single_view_or_exit(old_path, old_parsed, None);
        let new_spec = resolve_single_view_or_exit(new_path, new_parsed, None);
        return (old_spec, new_spec);
    };
    let in_old = layers_present(old_parsed).iter().any(|l| l == layer);
    let in_new = layers_present(new_parsed).iter().any(|l| l == layer);
    if !in_old && !in_new {
        eprintln_lossy!("{}: layer error: unknown layer '{}'", new_path, layer);
        process::exit(EXIT_ERROR);
    }

    let resolve_side = |path: &str, side: &ast::Spec, other: &ast::Spec, has_layer: bool| -> ast::Spec {
        if has_layer {
            let view = (!is_unlayered(side)).then_some(layer);
            return resolve_single_view_or_exit(path, side, view);
        }
        if is_unlayered(side) {
            return resolve_single_view_or_exit(path, side, None);
        }
        if let Some(ancestor) = nearest_ancestor_in(other, layer, &layers_for_pairing(side)) {
            return resolve_single_view_or_exit(path, side, Some(&ancestor));
        }
        match leaf_views(side).as_slice() {
            [whole] => resolve_single_view_or_exit(path, side, whole.as_deref()),
            _ => ast::Spec::default(),
        }
    };

    let old_spec = resolve_side(old_path, old_parsed, new_parsed, in_old);
    let new_spec = resolve_side(new_path, new_parsed, old_parsed, in_new);
    (old_spec, new_spec)
}

enum OptRenderSource {
    MultiLayer(ast::Spec, HashMap<String, Vec<verify::VerifyFinding>>),
    FlattenedView(ast::Spec, usize),
}

/// Renders an optimized `.bspec` file (preserving multi-layer structure when `target_layer` is
/// `None` even when imports were inlined, or flattening the chosen `--layer` view otherwise),
/// and verifies that the rendered text parses, resolves, passes sema, and introduces no findings
/// in any inner or leaf layer.
fn render_optimized_spec_or_exit(
    label: &str,
    raw_spec: &ast::Spec,
    source: OptRenderSource,
    target_layer: Option<&str>,
    before_findings: &[verify::VerifyFinding],
) -> String {
    let (rendered, mut inner_before_map) = match source {
        OptRenderSource::MultiLayer(mut raw_opt, inner_before_map) => {
            // All imported files were already merged into `raw_opt` by `load_file_recursive`;
            // clear `imports` on the self-contained `--out` artifact so re-checking it does
            // not double-load imported declarations while preserving every layer.
            raw_opt.imports.clear();
            (report::render_bspec(&raw_opt), inner_before_map)
        }
        OptRenderSource::FlattenedView(mut view_opt, target_idx) => {
            flatten_spec_to_single_layer(&mut view_opt, target_layer, target_idx);
            (report::render_bspec(&view_opt), HashMap::new())
        }
    };

    let mut reparsed = ast::Spec::default();
    if let Err(e) = parser::parse_into_spec(label, &rendered, &mut reparsed) {
        eprintln_lossy!("error: optimization rejected: rendered spec fails to parse: {}", e);
        process::exit(1);
    }
    for inner in inner_layer_names(&reparsed) {
        let reparsed_inner = match resolve_and_check_view(label, &reparsed, Some(&inner)) {
            Ok(v) => v,
            Err(errs) => {
                eprintln_lossy!(
                    "error: optimization rejected: rendered inner layer '{}' fails semantic checks:",
                    inner
                );
                for e in errs {
                    eprintln_lossy!("  {}", e);
                }
                process::exit(1);
            }
        };
        let before_inner = inner_before_map.entry(inner.clone()).or_insert_with(|| {
            let inner_label = format!("{} [layer={}]", label, inner);
            let orig_inner = resolve_and_check_view(&inner_label, raw_spec, Some(&inner))
                .expect("inner layer already validated");
            verify_for_optimize(&inner_label, &orig_inner)
        });
        let after_inner = verify_for_optimize(label, &reparsed_inner);
        let introduced_inner = optimize::findings_introduced(before_inner, &after_inner);
        if !introduced_inner.is_empty() {
            eprintln_lossy!(
                "error: optimization rejected: rendered inner layer '{}' introduces {} new finding(s):",
                inner,
                introduced_inner.len()
            );
            for f in introduced_inner {
                eprintln_lossy!("  [{}] {}: {}", f.kind, f.subject, f.message);
            }
            process::exit(1);
        }
    }
    let verified_view = match resolve_and_check_view(label, &reparsed, target_layer) {
        Ok(v) => v,
        Err(errs) => {
            eprintln_lossy!("error: optimization rejected: rendered spec fails semantic checks:");
            for e in errs {
                eprintln_lossy!("  {}", e);
            }
            process::exit(1);
        }
    };
    let after_findings = verify_for_optimize(label, &verified_view);
    let introduced = optimize::findings_introduced(before_findings, &after_findings);
    if !introduced.is_empty() {
        eprintln_lossy!("error: optimization rejected: rendered spec introduces {} new finding(s):", introduced.len());
        for f in introduced {
            eprintln_lossy!("  [{}] {}: {}", f.kind, f.subject, f.message);
        }
        process::exit(1);
    }
    rendered
}

fn flatten_spec_to_single_layer(spec: &mut ast::Spec, layer_name: Option<&str>, target_idx: usize) {
    let loc = ast::SrcLoc { line: 1, col: 1, file: 0 };
    let chosen_sub = subsystem_for_layer(spec, target_idx).cloned();
    spec.imports.clear();
    spec.layers = match layer_name {
        Some(name) => vec![ast::LayerDecl {
            name: name.to_string(),
            parent_name: None,
            parent_idx: None,
            loc,
            is_implicit: false,
        }],
        None => vec![ast::LayerDecl {
            name: "default".to_string(),
            parent_name: None,
            parent_idx: None,
            loc,
            is_implicit: true,
        }],
    };
    spec.subsystems = match chosen_sub {
        Some(mut sub) => {
            sub.layer_idx = layer_name.map(|_| 0);
            vec![sub]
        }
        None => Vec::new(),
    };
    spec.delegates.clear();
    spec.refine_resources.clear();
    spec.refine_actions.clear();
    for g in &mut spec.groups {
        g.layer_idx = 0;
    }
    for s in &mut spec.systems {
        s.layer_idx = 0;
    }
    for r in &mut spec.resources {
        r.layer_idx = 0;
    }
    for rel in &mut spec.relations {
        rel.layer_idx = 0;
    }
    for rule in &mut spec.rules {
        rule.layer_idx = 0;
    }
    for lv in &mut spec.liveness {
        lv.layer_idx = 0;
    }
    for p in &mut spec.permissions {
        p.layer_idx = 0;
    }
    for a in &mut spec.actions {
        a.layer_idx = 0;
        for b in &mut a.branches {
            b.layer_idx = 0;
        }
    }
    for e in &mut spec.events {
        e.layer_idx = 0;
    }
}

/// The layer views `check` verifies: the requested layer, or else every leaf layer, since
/// verifying only one leaf would leave its siblings' declarations unchecked.
fn check_views(spec: &ast::Spec, target_layer: Option<&str>) -> Vec<Option<String>> {
    if let Some(layer) = target_layer {
        return vec![Some(layer.to_string())];
    }
    let leaves = layers::leaf_layer_names(spec);
    if leaves.len() > 1 {
        leaves.into_iter().map(Some).collect()
    } else {
        vec![None]
    }
}

/// The view of `layer` (see `layers::resolve_layers`), resolved and sema-checked.
fn resolve_and_check_view(display_name: &str, spec: &ast::Spec, layer: Option<&str>) -> Result<ast::Spec, Vec<String>> {
    let mut view_spec = spec.clone();
    layers::resolve_layers(display_name, &mut view_spec, layer)?;
    sema::sema_check(display_name, &mut view_spec)?;
    Ok(view_spec)
}

/// The layers that are not leaves, each named once. `check` without `--layer` verifies only
/// the leaf views, but resolves and sema-checks these views too, so that a spec is rejected
/// for the same errors as by `load` (which stores every layer view).
fn inner_layer_names(spec: &ast::Spec) -> Vec<String> {
    let leaves = layers::leaf_layer_names(spec);
    let mut inner: Vec<String> = Vec::new();
    for layer in &spec.layers {
        if !leaves.contains(&layer.name) && !inner.contains(&layer.name) {
            inner.push(layer.name.clone());
        }
    }
    inner
}

/// Resolves and sema-checks the views of the `inner_layers` (checked only) and each of
/// `views` (returned for verification); on any error prints them (see `ViewErrors`) and exits.
fn resolve_views_or_exit(
    path: &str,
    spec: &ast::Spec,
    inner_layers: &[String],
    views: &[Option<String>],
    target_layer: Option<&str>,
    opts: verify::VerifyOptions,
) -> Vec<(String, ast::Spec)> {
    let mut resolved = Vec::new();
    let mut errors = ViewErrors::default();
    let mut view_idx = 0;
    let mut add_errors = |view_errors: Vec<String>| {
        errors.add_view(view_idx, view_errors);
        view_idx += 1;
    };
    for layer in inner_layers {
        let display_name = format!("{} [layer={}]", path, layer);
        if let Err(view_errors) = resolve_and_check_view(&display_name, spec, Some(layer)) {
            add_errors(view_errors);
        }
    }
    for view in views {
        let display_name = match view {
            Some(layer) => format!("{} [layer={}]", path, layer),
            None if spec.layers.len() > 1 => format!("{} [layers={}]", path, spec.layers.len()),
            None => path.to_string(),
        };
        match resolve_and_check_view(&display_name, spec, view.as_deref()) {
            Ok(view_spec) => resolved.push((display_name, view_spec)),
            Err(view_errors) => add_errors(view_errors),
        }
    }
    let errors = errors.into_messages();
    if !errors.is_empty() {
        exit_with_check_errors(path, target_layer, opts, &errors);
    }
    resolved
}

/// What a writer-layer error says (see `layers::check_references_visible_to_writer`): the
/// reference names something only a lower layer declares.
const WRITER_LAYER_HINT: &str = "only a lower layer declares it";

/// The semantic errors of several views of one spec, each reported once. Errors of an
/// ancestor layer repeat in every view that contains it, and the same reference may fail
/// differently per view: a view that resolves a reference to a lower layer's declaration
/// gives the writer-layer error, while a view without that declaration may report the name as
/// simply unknown (fields and states get the writer-layer error in every view). So per source location only one view's errors are kept, preferring a view that
/// gives the writer-layer error, which says what is actually wrong.
#[derive(Default)]
struct ViewErrors {
    /// `(view, message)` in report order.
    kept: Vec<(usize, String)>,
}

impl ViewErrors {
    /// The `file:line:col` a semantic error is reported at.
    fn location(error: &str) -> Option<&str> {
        error.split_once(": semantic error: ").map(|(loc, _)| loc)
    }

    fn add_view(&mut self, view: usize, errors: Vec<String>) {
        for error in errors {
            self.add(view, error);
        }
    }

    fn add(&mut self, view: usize, error: String) {
        if self.kept.iter().any(|(_, kept)| *kept == error) {
            return;
        }
        let Some(loc) = Self::location(&error) else {
            self.kept.push((view, error));
            return;
        };
        let at_loc_from_other_views: Vec<usize> =
            (0..self.kept.len()).filter(|&i| self.kept[i].0 != view && Self::location(&self.kept[i].1) == Some(loc)).collect();
        let Some(&first) = at_loc_from_other_views.first() else {
            self.kept.push((view, error));
            return;
        };
        let is_writer_error = |e: &str| e.contains(WRITER_LAYER_HINT);
        if !is_writer_error(&error) || at_loc_from_other_views.iter().any(|&i| is_writer_error(&self.kept[i].1)) {
            return;
        }
        // The writer-layer error replaces the other views' generic errors at its location.
        self.kept[first] = (view, error);
        for &i in at_loc_from_other_views[1..].iter().rev() {
            self.kept.remove(i);
        }
    }

    fn into_messages(self) -> Vec<String> {
        self.kept.into_iter().map(|(_, e)| e).collect()
    }
}
