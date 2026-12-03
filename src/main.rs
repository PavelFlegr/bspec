mod ast;
mod codegen_go;
mod codegen_rust;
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

use std::collections::HashSet;
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

fn print_usage() {
    eprintln!("Usage:");
    eprintln!("  bspec-rs check    [--layer <name>] [--json] [--scope 2-8] <file1.bspec> [file2.bspec ...]");
    eprintln!("  bspec-rs compile        [--target go|rust] [--layer <name>] [--out <dir>] [--pkg <name>] [--force] <file1.bspec> [...]");
    eprintln!("  bspec-rs import-openapi <spec.json|spec.yaml> --system <Name> [--out <file.bspec>]");
    eprintln!("  bspec-rs optimize [--layer <name>] <file1.bspec> [file2.bspec ...]");
    eprintln!("  bspec-rs diff     <old.bspec> <new.bspec>");
    eprintln!("  bspec-rs migrate  <old.bspec> <new.bspec> [--out <dir>]");
    eprintln!("  bspec-rs load     [--db bspec.db] <file1.bspec> [file2.bspec ...]");
    eprintln!("  bspec-rs serve    [--port 8080] [--db bspec.db]");
}

/// Exit status when a command could not run: usage, I/O, parse or semantic errors.
/// Status 1 is reserved for a result that needs attention (findings, breaking changes),
/// so scripts can tell "the spec has problems" from "the check did not happen".
const EXIT_ERROR: i32 = 2;

/// Reports a command-line usage error and exits with `EXIT_ERROR`.
fn usage_error(msg: &str) -> ! {
    eprintln!("error: {}", msg);
    print_usage();
    process::exit(EXIT_ERROR);
}

/// Reports errors that stopped `check` and exits with `EXIT_ERROR`. In `--json` mode they
/// are also printed as a JSON report on stdout, so a tool reading stdout sees why there
/// are no findings instead of empty output.
fn exit_with_check_errors(file: &str, layer: Option<&str>, opts: verify::VerifyOptions, errors: &[String]) -> ! {
    for e in errors {
        eprintln!("{}", e);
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
        eprintln!("{}", e);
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
            eprintln!("{}", e);
        }
        process::exit(EXIT_ERROR);
    }
    spec
}

/// Diffs every layer view of the old spec against the same layer of the new spec, so a
/// removal in any leaf layer is caught (not just in the deepest one).
fn diff_all_layers(old_path: &str, new_path: &str) -> Vec<diff::BreakingChange> {
    let explicit_layers = |spec: &ast::Spec| -> Vec<String> {
        spec.layers.iter().filter(|l| !l.is_implicit).map(|l| l.name.clone()).collect()
    };
    let old_layers = explicit_layers(&load_or_exit(old_path));
    let new_layers = explicit_layers(&load_or_exit(new_path));
    if old_layers.is_empty() {
        let old_spec = load_resolved_or_exit(old_path, None);
        let new_spec = load_resolved_or_exit(new_path, None);
        return diff::diff_specs(&old_spec, &new_spec);
    }

    let mut changes: Vec<diff::BreakingChange> = Vec::new();
    for layer in &old_layers {
        if !new_layers.contains(layer) {
            changes.push(diff::BreakingChange {
                kind: "BREAKING_REMOVED_LAYER",
                subject: layer.clone(),
                message: format!("Layer '{}' was removed.", layer),
            });
            continue;
        }
        let old_spec = load_resolved_or_exit(old_path, Some(layer));
        let new_spec = load_resolved_or_exit(new_path, Some(layer));
        // Ancestor-layer changes show up in every descendant view; report each once.
        for c in diff::diff_specs(&old_spec, &new_spec) {
            if !changes.contains(&c) {
                changes.push(c);
            }
        }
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

    if args[1] == "import-openapi" {
        let mut system_name: Option<String> = None;
        let mut out_path: Option<String> = None;
        let mut spec_path: Option<String> = None;
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--system" => system_name = Some(flag_value(&args, &mut i).to_string()),
                "--out" => out_path = Some(flag_value(&args, &mut i).to_string()),
                flag if flag.starts_with('-') => {
                    usage_error(&format!("unknown import-openapi argument '{}'", flag))
                }
                p => spec_path = Some(p.to_string()),
            }
            i += 1;
        }
        let sp = spec_path.unwrap_or_else(|| usage_error("missing OpenAPI spec path"));
        let sys = system_name.unwrap_or_else(|| usage_error("missing --system <Name>"));
        match openapi::import_openapi_to_bspec(Path::new(&sp), &sys) {
            Ok(bspec_src) => {
                if let Some(op) = out_path {
                    if let Err(e) = fs::write(&op, &bspec_src) {
                        eprintln!("error: failed to write '{}': {}", op, e);
                        process::exit(EXIT_ERROR);
                    }
                    println!("Imported {} -> {} (system={})", sp, op, sys);
                } else {
                    print!("{}", bspec_src);
                }
            }
            Err(e) => {
                eprintln!("error: {}", e);
                process::exit(EXIT_ERROR);
            }
        }
        return;
    }

    if args[1] == "compile" {
        let mut target = "go".to_string();
        let mut target_layer: Option<String> = None;
        let mut out_dir = "generated".to_string();
        let mut pkg_name: Option<String> = None;
        let mut force = false;
        let mut paths: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--target" if i + 1 < args.len() => {
                    i += 1;
                    target = args[i].clone();
                }
                "--layer" if i + 1 < args.len() => {
                    i += 1;
                    target_layer = Some(args[i].clone());
                }
                "--out" if i + 1 < args.len() => {
                    i += 1;
                    out_dir = args[i].clone();
                }
                "--pkg" if i + 1 < args.len() => {
                    i += 1;
                    pkg_name = Some(args[i].clone());
                }
                "--force" => {
                    force = true;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("error: unknown compile argument '{}'", flag);
                    print_usage();
                    process::exit(2);
                }
                p => paths.push(p.to_string()),
            }
            i += 1;
        }
        if paths.is_empty() {
            print_usage();
            process::exit(2);
        }
        if target != "go" && target != "rust" {
            eprintln!("error: unsupported target '{}' (supported: go, rust)", target);
            process::exit(2);
        }
        let mut spec = ast::Spec::default();
        let mut visited = HashSet::new();
        for p in &paths {
            if let Err(e) = load_file_recursive(Path::new(p), &mut visited, &mut spec) {
                eprintln!("{}", e);
                process::exit(1);
            }
        }
        let label = paths[0].clone();
        if let Err(errs) = layers::resolve_layers(&label, &mut spec, target_layer.as_deref()) {
            for e in errs { eprintln!("{}", e); }
            process::exit(1);
        }
        if let Err(errs) = sema::sema_check(&label, &mut spec) {
            for e in errs { eprintln!("{}", e); }
            process::exit(1);
        }
        let findings = verify::verify_spec_collect(
            &label,
            &spec,
            verify::VerifyOptions { scope: 3, json_mode: false },
        );
        if !findings.is_empty() && !force {
            eprintln!(
                "error: refusing to compile '{}' with {} verification finding(s) (pass --force to override):",
                label,
                findings.len()
            );
            for f in &findings {
                eprintln!("  [{}] {}: {}", f.kind, f.subject, f.message);
            }
            process::exit(1);
        }
        let pkg = pkg_name
            .or_else(|| spec.subsystems.first().cloned())
            .unwrap_or_else(|| "bspecgen".to_string());
        let compiled_files = if target == "rust" {
            codegen_rust::compile_to_rust(&spec, Path::new(&out_dir), &pkg).map(|r| r.files)
        } else {
            codegen_go::compile_to_go(&spec, Path::new(&out_dir), &pkg).map(|r| r.files)
        };
        match compiled_files {
            Ok(files) => {
                println!(
                    "Compiled {} -> {} ({} files, target={}, pkg={})",
                    label,
                    out_dir,
                    files.len(),
                    target,
                    pkg.to_lowercase()
                );
                for f in files {
                    println!("  {}", f);
                }
            }
            Err(e) => {
                eprintln!("error: {}", e);
                process::exit(1);
            }
        }
        return;
    }

    if args[1] == "migrate" {
        let mut out_file: Option<String> = None;
        let mut positional: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--out" if i + 1 < args.len() => {
                    i += 1;
                    out_file = Some(args[i].clone());
                }
                flag if flag.starts_with('-') => {
                    eprintln!("error: unknown migrate argument '{}'", flag);
                    print_usage();
                    process::exit(2);
                }
                p => positional.push(p.to_string()),
            }
            i += 1;
        }
        if positional.len() != 2 {
            print_usage();
            process::exit(2);
        }
        let load_resolved = |path: &str| -> ast::Spec {
            let mut spec = ast::Spec::default();
            let mut visited = HashSet::new();
            if let Err(e) = load_file_recursive(Path::new(path), &mut visited, &mut spec) {
                eprintln!("{}", e);
                process::exit(1);
            }
            if let Err(errs) = layers::resolve_layers(path, &mut spec, None) {
                for e in errs { eprintln!("{}", e); }
                process::exit(1);
            }
            if let Err(errs) = sema::sema_check(path, &mut spec) {
                for e in errs { eprintln!("{}", e); }
                process::exit(1);
            }
            spec
        };
        let old_spec = load_resolved(&positional[0]);
        let new_spec = load_resolved(&positional[1]);
        let mig = diff::generate_migration_sql(&old_spec, &new_spec);
        if let Some(ref dir) = out_file {
            let out_path = Path::new(dir);
            if let Err(e) = fs::create_dir_all(out_path) {
                eprintln!("error: failed to create '{}': {}", dir, e);
                process::exit(1);
            }
            for (fname, content) in [
                ("01_expand.sql", &mig.expand_sql),
                ("02_backfill.sql", &mig.backfill_sql),
                ("03_contract.sql", &mig.contract_sql),
            ] {
                let fp = out_path.join(fname);
                if let Err(e) = fs::write(&fp, content) {
                    eprintln!("error: failed to write '{}': {}", fp.display(), e);
                    process::exit(1);
                }
            }
            println!(
                "Wrote 3-stage zero-downtime migration to {}/ (expand={}, backfill={}, contract={})",
                dir, mig.expand_ops, mig.backfill_ops, mig.contract_ops
            );
            println!("  {}/01_expand.sql", dir);
            println!("  {}/02_backfill.sql", dir);
            println!("  {}/03_contract.sql", dir);
        } else {
            println!("{}\n{}\n{}", mig.expand_sql, mig.backfill_sql, mig.contract_sql);
            eprintln!(
                "-- 3-stage plan: expand={} op(s), backfill={} op(s), contract={} op(s)",
                mig.expand_ops, mig.backfill_ops, mig.contract_ops
            );
        }
        return;
    }

    if args[1] == "diff" {
        if args.len() != 4 {
            print_usage();
            process::exit(2);
        }
        let changes = diff_all_layers(&args[2], &args[3]);
        if changes.is_empty() {
            report::write_stdout_or_exit(&format!("OK: no breaking changes between '{}' and '{}'\n", args[2], args[3]), 0);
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
                eprintln!("{}", e);
                process::exit(EXIT_ERROR);
            }
        }
        let label = paths[0].clone();
        if let Err(errs) = layers::resolve_layers(&label, &mut spec, target_layer.as_deref()) {
            for e in errs {
                eprintln!("{}", e);
            }
            process::exit(EXIT_ERROR);
        }
        if let Err(errs) = sema::sema_check(&label, &mut spec) {
            for e in errs {
                eprintln!("{}", e);
            }
            process::exit(EXIT_ERROR);
        }
        let before = verify::verify_spec_collect(
            &label,
            &spec,
            verify::VerifyOptions { scope: 3, json_mode: false },
        );
        let changes = optimize::optimize_spec(&mut spec);
        // The rewrites are heuristics: re-check sema and verify, and refuse the result if it
        // broke the spec or introduced any finding the original did not have.
        if let Err(errs) = sema::sema_check(&label, &mut spec) {
            eprintln!("error: optimization rejected: the rewritten spec fails semantic checks:");
            for e in errs {
                eprintln!("  {}", e);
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
            eprintln!("error: optimization rejected: it introduces {} new finding(s):", introduced.len());
            for f in introduced {
                eprintln!("  [{}] {}: {}", f.kind, f.subject, f.message);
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
                eprintln!("{}", e);
                process::exit(EXIT_ERROR);
            }
        }
        let database = match db::Db::open(&db_path) {
            Ok(d) => d,
            Err(e) => {
                eprintln!("error: {}", e);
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
            eprintln!("error: failed to load spec into '{}': {}", db_path, e);
            process::exit(EXIT_ERROR);
        }
        // Count what was actually stored (an unlayered spec is stored as one 'default' layer).
        let layer_count = match database.load_layers() {
            Ok(layers) => layers.len(),
            Err(e) => {
                eprintln!("error: {}", e);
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
            eprintln!("error: {}", e);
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
        print_usage();
        process::exit(2);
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
