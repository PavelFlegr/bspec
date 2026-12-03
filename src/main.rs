mod ast;
mod db;
mod deep_stack;
mod diff;
mod layers;
mod lexer;
mod optimize;
mod parser;
mod report;
mod sema;
mod smt;
mod validate;
mod verify;
mod web;

use std::collections::HashSet;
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
    eprintln_lossy!("  bspec-rs check    [--layer <name>] [--json] [--scope 2-8] <file1.bspec> [file2.bspec ...]");
    eprintln_lossy!("  bspec-rs optimize [--layer <name>] <file1.bspec> [file2.bspec ...]");
    eprintln_lossy!("  bspec-rs diff     [--layer <name>] <old.bspec> <new.bspec>");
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
    args.first().is_some_and(|cmd| cmd == "check") && args.iter().any(|a| a == "--json")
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

/// Returns the value after the flag at `args[*i]` and advances `i` onto it.
fn flag_value<'a>(args: &'a [String], i: &mut usize) -> &'a str {
    let flag = &args[*i];
    *i += 1;
    match args.get(*i) {
        Some(v) => v,
        None => usage_error(&format!("missing value for {}", flag)),
    }
}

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

/// Parses `path` and resolves it to the view of `layer` (deepest leaf if `None`).
fn load_resolved_or_exit(path: &str, layer: Option<&str>) -> ast::Spec {
    let mut spec = load_or_exit(path);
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

/// Names of the layers a spec declares (none for an unlayered spec).
fn explicit_layer_names(spec: &ast::Spec) -> Vec<String> {
    spec.layers.iter().filter(|l| !l.is_implicit).map(|l| l.name.clone()).collect()
}

/// Diffs the old spec against the new one, view by view:
/// - with `--layer`, only that layer's view (an unlayered side is compared as a whole);
/// - with an unlayered old spec, against every leaf view of the new spec (one view if it
///   has a single leaf), since an unlayered spec has no layer to pair views by;
/// - otherwise every layer of the old spec against the same layer of the new spec, so a
///   removal in any leaf layer is caught (not just in the deepest one).
///
/// A change found in several views (an ancestor's change shows up in every descendant view)
/// is reported once.
fn diff_views(old_path: &str, new_path: &str, layer: Option<&str>) -> Vec<diff::BreakingChange> {
    let old_layers = explicit_layer_names(&load_or_exit(old_path));
    let new_spec = load_or_exit(new_path);
    let new_layers = explicit_layer_names(&new_spec);
    // The view of `layer` in a spec, or the whole spec when it has no layers.
    let view_of = |layers: &[String], layer: &str| (!layers.is_empty()).then(|| layer.to_string());

    let mut changes: Vec<diff::BreakingChange> = Vec::new();
    let add_view_diff = |changes: &mut Vec<diff::BreakingChange>, old_view: Option<String>, new_view: Option<String>| {
        let old_spec = load_resolved_or_exit(old_path, old_view.as_deref());
        let new_spec = load_resolved_or_exit(new_path, new_view.as_deref());
        for c in diff::diff_specs(&old_spec, &new_spec) {
            if !changes.contains(&c) {
                changes.push(c);
            }
        }
    };

    if let Some(layer) = layer {
        for (path, layers) in [(old_path, &old_layers), (new_path, &new_layers)] {
            if !layers.is_empty() && !layers.iter().any(|l| l == layer) {
                eprintln_lossy!("{}: layer error: unknown layer '{}'", path, layer);
                process::exit(EXIT_ERROR);
            }
        }
        add_view_diff(&mut changes, view_of(&old_layers, layer), view_of(&new_layers, layer));
        return changes;
    }

    if old_layers.is_empty() {
        let new_leaves = layers::leaf_layer_names(&new_spec);
        if new_leaves.len() > 1 {
            for leaf in new_leaves {
                add_view_diff(&mut changes, None, Some(leaf));
            }
        } else {
            add_view_diff(&mut changes, None, None);
        }
        return changes;
    }

    for layer in &old_layers {
        if !new_layers.contains(layer) {
            let removal = diff::BreakingChange {
                kind: "BREAKING_REMOVED_LAYER",
                subject: layer.clone(),
                message: format!("Layer '{}' was removed.", layer),
            };
            if !changes.contains(&removal) {
                changes.push(removal);
            }
            continue;
        }
        add_view_diff(&mut changes, Some(layer.clone()), Some(layer.clone()));
    }
    changes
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

    if args[1] == "diff" {
        let mut target_layer: Option<String> = None;
        let mut paths: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--layer" => target_layer = Some(flag_value(&args, &mut i).to_string()),
                flag if flag.starts_with('-') => usage_error(&format!("unknown diff argument '{}'", flag)),
                p => paths.push(p.to_string()),
            }
            i += 1;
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
            let _ = writeln!(out, "[{}] ({}) {}", c.kind, c.subject, c.message);
        }
        let _ = writeln!(out, "\nBREAKING: {} breaking change(s) detected.", changes.len());
        report::write_stdout_or_exit(&out, 1);
        process::exit(1);
    }

    if args[1] == "optimize" {
        let mut target_layer: Option<String> = None;
        let mut paths: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--layer" => target_layer = Some(flag_value(&args, &mut i).to_string()),
                flag if flag.starts_with('-') => usage_error(&format!("unknown optimize argument '{}'", flag)),
                p => paths.push(p.to_string()),
            }
            i += 1;
        }
        if paths.is_empty() {
            print_usage();
            process::exit(2);
        }
        let mut spec = ast::Spec::default();
        let mut visited = HashSet::new();
        for p in &paths {
            if let Err(e) = load_file_recursive(Path::new(p), &mut visited, &mut spec) {
                eprintln_lossy!("{}", e);
                process::exit(EXIT_ERROR);
            }
        }
        let label = paths[0].clone();
        if let Err(errs) = layers::resolve_layers(&label, &mut spec, target_layer.as_deref()) {
            for e in errs {
                eprintln_lossy!("{}", e);
            }
            process::exit(EXIT_ERROR);
        }
        if let Err(errs) = sema::sema_check(&label, &mut spec) {
            for e in errs {
                eprintln_lossy!("{}", e);
            }
            process::exit(EXIT_ERROR);
        }
        let before = verify::verify_spec_collect(
            &label,
            &spec,
            verify::VerifyOptions { scope: 3, json_mode: false },
        );
        let original = spec.clone();
        let changes = optimize::optimize_spec(&mut spec);
        // The rewrites are heuristics: re-check sema and verify, and refuse the result if it
        // broke the spec or introduced any finding the original did not have.
        if let Err(errs) = sema::sema_check(&label, &mut spec) {
            eprintln_lossy!("error: optimization rejected: the rewritten spec fails semantic checks:");
            for e in errs {
                eprintln_lossy!("  {}", e);
            }
            process::exit(1);
        }
        // The verifier only sees what it reports; also refuse rewrites that change what a flow
        // does (an effect dropped, reordered or moved to another row, a lost lock).
        let problems = optimize::rewrite_problems(&original, &spec);
        if !problems.is_empty() {
            eprintln_lossy!("error: optimization rejected: it changes the meaning of {} flow(s):", problems.len());
            for p in problems {
                eprintln_lossy!("  {}", p);
            }
            process::exit(1);
        }
        let after = verify::verify_spec_collect(
            &label,
            &spec,
            verify::VerifyOptions { scope: 3, json_mode: false },
        );
        let introduced = optimize::findings_introduced(&before, &after);
        if !introduced.is_empty() {
            eprintln_lossy!("error: optimization rejected: it introduces {} new finding(s):", introduced.len());
            for f in introduced {
                eprintln_lossy!("  [{}] {}: {}", f.kind, f.subject, f.message);
            }
            process::exit(1);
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
                flag if flag.starts_with('-') => usage_error(&format!("unknown load argument '{}'", flag)),
                p => paths.push(p.to_string()),
            }
            i += 1;
        }
        if paths.is_empty() {
            print_usage();
            process::exit(2);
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
        // Re-reads the files for each layer view the import check resolves.
        let parse_fresh = || {
            let mut fresh = ast::Spec::default();
            let mut fresh_visited = HashSet::new();
            for p in &paths {
                load_file_recursive(Path::new(p), &mut fresh_visited, &mut fresh)?;
            }
            Ok(fresh)
        };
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
    let mut paths: Vec<String> = Vec::new();

    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => opts.json_mode = true,
            "--layer" => target_layer = Some(flag_value(&args, &mut i).to_string()),
            "--scope" => {
                let value = flag_value(&args, &mut i);
                opts.scope = match value.parse() {
                    Ok(n) if (2..=8).contains(&n) => n,
                    _ => usage_error(&format!("invalid --scope '{}' (expected an integer from 2 to 8)", value)),
                };
            }
            flag if flag.starts_with('-') => usage_error(&format!("unknown flag '{}'", flag)),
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
            exit_with_check_errors(&paths[0], target_layer.as_deref(), opts, &[e]);
        }
    }

    let views = check_views(&spec, target_layer.as_deref());
    let resolved = resolve_views_or_exit(&paths[0], &spec, &views, target_layer.as_deref(), opts);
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

/// Resolves and sema-checks each view of `spec`; on any error prints all of them (once each,
/// since ancestor-layer errors repeat in every descendant view) and exits.
fn resolve_views_or_exit(
    path: &str,
    spec: &ast::Spec,
    views: &[Option<String>],
    target_layer: Option<&str>,
    opts: verify::VerifyOptions,
) -> Vec<(String, ast::Spec)> {
    let mut resolved = Vec::new();
    let mut errors: Vec<String> = Vec::new();
    for view in views {
        let display_name = match view {
            Some(layer) => format!("{} [layer={}]", path, layer),
            None if spec.layers.len() > 1 => format!("{} [layers={}]", path, spec.layers.len()),
            None => path.to_string(),
        };
        let mut view_spec = spec.clone();
        let view_errors = layers::resolve_layers(&display_name, &mut view_spec, view.as_deref())
            .and_then(|_| sema::sema_check(&display_name, &mut view_spec))
            .err()
            .unwrap_or_default();
        if view_errors.is_empty() {
            resolved.push((display_name, view_spec));
        }
        for e in view_errors {
            if !errors.contains(&e) {
                errors.push(e);
            }
        }
    }
    if !errors.is_empty() {
        exit_with_check_errors(path, target_layer, opts, &errors);
    }
    resolved
}
