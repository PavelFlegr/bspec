mod ast;
mod db;
mod diff;
mod layers;
mod lexer;
mod optimize;
mod parser;
mod sema;
mod smt;
mod verify;
mod web;

use std::collections::HashSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

fn print_usage() {
    eprintln!("Usage:");
    eprintln!("  bspec-rs check    [--layer <name>] [--json] [--scope N] <file1.bspec> [file2.bspec ...]");
    eprintln!("  bspec-rs optimize [--layer <name>] <file1.bspec> [file2.bspec ...]");
    eprintln!("  bspec-rs diff     <old.bspec> <new.bspec>");
    eprintln!("  bspec-rs load     [--db bspec.db] <file1.bspec> [file2.bspec ...]");
    eprintln!("  bspec-rs serve    [--port 8080] [--db bspec.db]");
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
        process::exit(1);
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
        process::exit(1);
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
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        print_usage();
        process::exit(2);
    }

    if args[1] == "diff" {
        if args.len() != 4 {
            print_usage();
            process::exit(2);
        }
        let changes = diff_all_layers(&args[2], &args[3]);
        if changes.is_empty() {
            println!("OK: no breaking changes between '{}' and '{}'", args[2], args[3]);
            return;
        }
        for c in &changes {
            println!("[{}] ({}) {}", c.kind, c.subject, c.message);
        }
        println!("\nBREAKING: {} breaking change(s) detected.", changes.len());
        process::exit(1);
    }

    if args[1] == "optimize" {
        let mut target_layer: Option<String> = None;
        let mut paths: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--layer" if i + 1 < args.len() => {
                    i += 1;
                    target_layer = Some(args[i].clone());
                }
                flag if flag.starts_with('-') => {
                    eprintln!("error: unknown optimize argument '{}'", flag);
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
            for e in errs {
                eprintln!("{}", e);
            }
            process::exit(1);
        }
        if let Err(errs) = sema::sema_check(&label, &mut spec) {
            for e in errs {
                eprintln!("{}", e);
            }
            process::exit(1);
        }
        let before = verify::verify_spec_collect(
            &label,
            &spec,
            verify::VerifyOptions { scope: 3, json_mode: false },
        );
        let changes = optimize::optimize_spec(&mut spec);
        // Re-check sema & verify after optimization to confirm every constraint is preserved!
        let _ = sema::sema_check(&label, &mut spec);
        let after = verify::verify_spec_collect(
            &label,
            &spec,
            verify::VerifyOptions { scope: 3, json_mode: false },
        );
        println!(
            "Optimized {}: {} change(s), findings {} -> {}",
            label,
            changes.len(),
            before.len(),
            after.len()
        );
        for c in &changes {
            println!("  [{}] {} — {}", c.pass, c.target, c.description);
        }
        if !after.is_empty() {
            println!("\nRemaining findings ({}):", after.len());
            for f in &after {
                println!("  [{}] {}: {}", f.kind, f.subject, f.message);
            }
        }
        return;
    }

    if args[1] == "load" {
        let mut db_path = "bspec.db".to_string();
        let mut paths: Vec<String> = Vec::new();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--db" if i + 1 < args.len() => {
                    i += 1;
                    db_path = args[i].clone();
                }
                flag if flag.starts_with('-') => {
                    eprintln!("error: unknown load argument '{}'", flag);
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
        let mut spec = ast::Spec::default();
        let mut visited = HashSet::new();
        for p in &paths {
            if let Err(e) = load_file_recursive(Path::new(p), &mut visited, &mut spec) {
                eprintln!("{}", e);
                process::exit(1);
            }
        }
        let database = match db::Db::open(&db_path) {
            Ok(d) => d,
            Err(e) => {
                eprintln!("error: {}", e);
                process::exit(1);
            }
        };
        if let Err(e) = database.replace_from_spec(&spec) {
            eprintln!("error: failed to load spec into '{}': {}", db_path, e);
            process::exit(1);
        }
        println!(
            "Loaded {} layer(s), {} system(s), {} resource(s), {} action(s), {} event(s) into {}",
            spec.layers.len().max(1),
            spec.systems.len(),
            spec.resources.len(),
            spec.actions.len(),
            spec.events.len(),
            db_path
        );
        return;
    }

    if args[1] == "serve" {
        let mut port: u16 = 8080;
        let mut db_path = "bspec.db".to_string();
        let mut i = 2;
        while i < args.len() {
            match args[i].as_str() {
                "--port" if i + 1 < args.len() => {
                    i += 1;
                    port = args[i].parse().unwrap_or(8080);
                }
                "--db" if i + 1 < args.len() => {
                    i += 1;
                    db_path = args[i].clone();
                }
                other => {
                    eprintln!("error: unknown serve argument '{}'", other);
                    print_usage();
                    process::exit(2);
                }
            }
            i += 1;
        }
        if let Err(e) = web::run_server(&db_path, port) {
            eprintln!("error: {}", e);
            process::exit(1);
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
            "--layer" => {
                i += 1;
                if i >= args.len() {
                    print_usage();
                    process::exit(2);
                }
                target_layer = Some(args[i].clone());
            }
            "--scope" => {
                i += 1;
                if i >= args.len() {
                    print_usage();
                    process::exit(2);
                }
                opts.scope = args[i].parse().unwrap_or(3);
            }
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", flag);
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

    let mut spec = ast::Spec::default();
    let mut visited = HashSet::new();
    for p in &paths {
        if let Err(e) = load_file_recursive(Path::new(p), &mut visited, &mut spec) {
            eprintln!("{}", e);
            process::exit(1);
        }
    }

    let display_name = if let Some(ref l) = target_layer {
        format!("{} [layer={}]", paths[0], l)
    } else if spec.layers.len() > 1 {
        format!("{} [layers={}]", paths[0], spec.layers.len())
    } else {
        paths[0].clone()
    };

    if let Err(errs) = layers::resolve_layers(&display_name, &mut spec, target_layer.as_deref()) {
        for e in errs {
            eprintln!("{}", e);
        }
        process::exit(1);
    }

    if let Err(errs) = sema::sema_check(&display_name, &mut spec) {
        for e in errs {
            eprintln!("{}", e);
        }
        process::exit(1);
    }

    let findings = verify::verify_spec(&display_name, &spec, opts);
    if findings > 0 {
        process::exit(1);
    }
}
