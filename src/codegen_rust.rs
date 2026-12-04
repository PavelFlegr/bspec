use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

use crate::ast::*;

pub struct RustCodegenResult {
    pub files: Vec<String>,
}

pub fn compile_to_rust(
    spec: &Spec,
    out_dir: &Path,
    pkg_name: &str,
) -> Result<RustCodegenResult, String> {
    let src_dir = out_dir.join("src");
    fs::create_dir_all(&src_dir)
        .map_err(|e| format!("failed to create output dir '{}': {}", src_dir.display(), e))?;

    let crate_name = sanitize_crate(pkg_name);
    let mut written = Vec::new();

    let files: Vec<(String, String)> = vec![
        ("Cargo.toml".to_string(), gen_cargo_toml(&crate_name)),
        (".cargo/config.toml".to_string(), gen_cargo_config_toml()),
        ("schema.sql".to_string(), gen_schema_sql(spec)),
        ("src/lib.rs".to_string(), gen_fused_lib_rs(spec, &crate_name)),
        ("src/main.rs".to_string(), gen_main_rs(spec, &crate_name)),
        ("openapi.json".to_string(), gen_openapi_json(spec, &crate_name)),
        ("docker-compose.yml".to_string(), gen_docker_compose_yml(spec, &crate_name)),
        ("Dockerfile".to_string(), gen_dockerfile(&crate_name)),
        (".dockerignore".to_string(), "target\n.git\n".to_string()),
        ("k8s.yaml".to_string(), gen_k8s_yaml(spec, &crate_name)),
    ];

    for (rel, content) in files {
        let p = out_dir.join(&rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create dir '{}': {}", parent.display(), e))?;
        }
        fs::write(&p, content)
            .map_err(|e| format!("failed to write '{}': {}", p.display(), e))?;
        written.push(p.to_string_lossy().into_owned());
    }

    let rs_files: Vec<&String> = written.iter().filter(|p| p.ends_with(".rs")).collect();
    if !rs_files.is_empty() {
        let _ = Command::new("rustfmt")
            .arg("--edition")
            .arg("2021")
            .args(&rs_files)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }

    Ok(RustCodegenResult { files: written })
}

/* ==================== Naming & Const Hashing Helpers ==================== */

fn sanitize_crate(s: &str) -> String {
    let mut out = String::new();
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        } else if ch == '-' {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().unwrap().is_ascii_digit() {
        format!("bspec_{}", out)
    } else {
        out
    }
}

fn to_pascal(s: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in s.chars() {
        if ch == '_' || ch == '.' || ch == '-' || ch == ' ' {
            cap = true;
        } else if cap {
            out.push(ch.to_ascii_uppercase());
            cap = false;
        } else {
            out.push(ch);
        }
    }
    out
}

fn to_snake(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    for (i, &ch) in chars.iter().enumerate() {
        if ch == '.' || ch == '-' || ch == ' ' {
            if !out.ends_with('_') {
                out.push('_');
            }
        } else if ch.is_ascii_uppercase() {
            let prev_lower = i > 0 && chars[i - 1].is_ascii_lowercase();
            let next_lower = i + 1 < chars.len() && chars[i + 1].is_ascii_lowercase();
            if i > 0 && !out.ends_with('_') && (prev_lower || next_lower) {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    match out.as_str() {
        "type" | "fn" | "match" | "loop" | "in" | "ref" | "mut" | "mod" | "pub" | "use"
        | "struct" | "enum" | "trait" | "impl" | "let" | "const" | "static" | "return"
        | "if" | "else" | "for" | "while" | "break" | "continue" | "self" | "super"
        | "crate" | "as" | "where" | "async" | "await" | "move" | "dyn" => {
            format!("r#{}", out)
        }
        _ => out,
    }
}

fn to_sql_ident(s: &str) -> String {
    to_snake(s).replace("r#", "")
}

/// Escapes PostgreSQL reserved words for SQL strings inside Rust string literals (`\"order\"`).
fn to_sql_quoted(s: &str) -> String {
    let raw = to_sql_ident(s);
    match raw.as_str() {
        "order" | "user" | "group" | "table" | "select" | "where" | "from" | "limit"
        | "offset" | "check" | "default" | "index" | "primary" | "foreign" | "references"
        | "constraint" | "grant" | "all" | "and" | "or" | "not" | "in" | "as" | "to"
        | "end" | "case" | "when" | "then" | "else" | "do" | "for" | "on" | "is" => {
            format!("\\\"{}\\\"", raw)
        }
        _ => raw,
    }
}

fn to_screaming(s: &str) -> String {
    to_sql_ident(s).to_ascii_uppercase()
}

fn fnv1a_64_const(s: &str) -> i64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in s.as_bytes() {
        h ^= *b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h as i64
}

fn is_compact_str_field(ty: &ValueType) -> bool {
    matches!(
        ty,
        ValueType::Key | ValueType::Actor | ValueType::Resource { .. } | ValueType::State { .. } | ValueType::Unknown
    )
}

fn rust_field_type(ty: &ValueType) -> String {
    if is_compact_str_field(ty) {
        "CompactString".to_string()
    } else {
        rust_owned_type(ty, false)
    }
}

fn rust_owned_type(ty: &ValueType, struct_for_res: bool) -> String {
    match ty {
        ValueType::Int => "i64".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::Key | ValueType::Actor => "String".to_string(),
        ValueType::Resource { name, .. } => {
            if struct_for_res {
                to_pascal(name)
            } else {
                "String".to_string()
            }
        }
        ValueType::State { .. } | ValueType::Unknown => "String".to_string(),
    }
}

fn rust_param_type(ty: &ValueType, mutable_res: bool) -> String {
    match ty {
        ValueType::Int => "i64".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::Key | ValueType::Actor => "&str".to_string(),
        ValueType::Resource { name, .. } => {
            if mutable_res {
                format!("&mut {}", to_pascal(name))
            } else {
                format!("&{}", to_pascal(name))
            }
        }
        ValueType::State { .. } | ValueType::Unknown => "&str".to_string(),
    }
}

fn rust_zero_expr(ty: &ValueType, struct_for_res: bool) -> String {
    match ty {
        ValueType::Int => "0i64".to_string(),
        ValueType::Bool => "false".to_string(),
        ValueType::Key | ValueType::Actor | ValueType::State { .. } | ValueType::Unknown => {
            "String::new()".to_string()
        }
        ValueType::Resource { name, .. } => {
            if struct_for_res {
                format!("{}::default()", to_pascal(name))
            } else {
                "String::new()".to_string()
            }
        }
    }
}

fn rust_zero_param(ty: &ValueType) -> String {
    match ty {
        ValueType::Int => "0i64".to_string(),
        ValueType::Bool => "false".to_string(),
        ValueType::Key | ValueType::Actor | ValueType::State { .. } | ValueType::Unknown => {
            "\"\"".to_string()
        }
        ValueType::Resource { name, .. } => format!("&{}::default()", to_pascal(name)),
    }
}

fn pg_ident(name: &str) -> String {
    let s = to_sql_ident(name);
    match s.as_str() {
        "order" | "user" | "group" | "table" | "select" | "where" | "from" | "limit"
        | "offset" | "check" | "default" | "index" | "primary" | "foreign" | "references"
        | "constraint" | "grant" | "all" | "and" | "or" | "not" | "in" | "as" | "to"
        | "end" | "case" | "when" | "then" | "else" | "do" | "for" | "on" | "is" => {
            format!("\"{}\"", s)
        }
        _ => s,
    }
}

fn gen_schema_sql(spec: &Spec) -> String {
    let mut out = String::new();
    out.push_str("-- Generated by bspec-rs compiler (PostgreSQL DDL)\n");
    out.push_str("-- Verified invariants, state machines, indexes, idempotency keys & outbox.\n\n");

    for r in &spec.resources {
        let tbl = pg_ident(&r.name);
        let tbl_raw = to_sql_ident(&r.name);
        out.push_str(&format!("CREATE TABLE IF NOT EXISTS {} (\n", tbl));
        let mut col_defs: Vec<(String, Option<&'static str>)> =
            vec![("id TEXT PRIMARY KEY".to_string(), None)];
        if !r.states.is_empty() {
            let quoted: Vec<String> = r.states.iter().map(|s| format!("'{}'", s)).collect();
            let def = r
                .initial_state
                .as_deref()
                .unwrap_or_else(|| r.states[0].as_str());
            col_defs.push((
                format!(
                    "state TEXT NOT NULL DEFAULT '{}' CHECK (state IN ({}))",
                    def,
                    quoted.join(", ")
                ),
                None,
            ));
        }
        for f in &r.fields {
            let col = pg_ident(&f.name);
            let sql_ty = match &f.ty {
                ValueType::Int => "BIGINT NOT NULL DEFAULT 0".to_string(),
                ValueType::Bool => "BOOLEAN NOT NULL DEFAULT FALSE".to_string(),
                ValueType::Key | ValueType::Actor => "TEXT NOT NULL DEFAULT ''".to_string(),
                ValueType::Resource { name, .. } => {
                    format!("TEXT NOT NULL REFERENCES {}(id)", pg_ident(name))
                }
                _ => "TEXT NOT NULL DEFAULT ''".to_string(),
            };
            let pii_note = if f.is_pii {
                Some("-- PII / SENSITIVE")
            } else {
                None
            };
            col_defs.push((format!("{} {}", col, sql_ty), pii_note));
        }
        col_defs.push(("version BIGINT NOT NULL DEFAULT 0".to_string(), None));

        for (ci, (def, comment)) in col_defs.iter().enumerate() {
            let comma = if ci + 1 < col_defs.len() { "," } else { "" };
            if let Some(cmt) = comment {
                out.push_str(&format!("    {}{} {}\n", def, comma, cmt));
            } else {
                out.push_str(&format!("    {}{}\n", def, comma));
            }
        }
        out.push_str(");\n");

        for (ii, ix) in r.indexes.iter().enumerate() {
            let cols: Vec<String> = ix.columns.iter().map(|c| pg_ident(c)).collect();
            let uniq = if ix.is_unique { "UNIQUE " } else { "" };
            out.push_str(&format!(
                "CREATE {}INDEX IF NOT EXISTS idx_{}_{} ON {} ({});\n",
                uniq,
                tbl_raw,
                ii + 1,
                tbl,
                cols.join(", ")
            ));
        }
        out.push('\n');
    }

    for rel in &spec.relations {
        let rtbl = to_sql_ident(&rel.name);
        out.push_str(&format!(
            "CREATE TABLE IF NOT EXISTS rel_{} (\n\
             \x20   left_id  TEXT NOT NULL,\n\
             \x20   right_id TEXT NOT NULL,\n\
             \x20   PRIMARY KEY (left_id, right_id)\n\
             );\n\n",
            rtbl
        ));
    }

    let has_idem_key = spec.actions.iter().any(|a| a.idempotency_key.is_some())
        || spec.events.iter().any(|e| e.idempotency_key.is_some());
    if has_idem_key {
        out.push_str(
            "CREATE TABLE IF NOT EXISTS idempotency_keys (\n\
             \x20   action_name TEXT NOT NULL,\n\
             \x20   idem_key    TEXT NOT NULL,\n\
             \x20   created_at  TIMESTAMPTZ NOT NULL DEFAULT NOW(),\n\
             \x20   PRIMARY KEY (action_name, idem_key)\n\
             );\n\n",
        );
    }

    if !spec.events.is_empty() {
        out.push_str(
            "CREATE TABLE IF NOT EXISTS outbox_events (\n\
             \x20   id           BIGSERIAL PRIMARY KEY,\n\
             \x20   event_name   TEXT NOT NULL,\n\
             \x20   payload_json JSONB NOT NULL,\n\
             \x20   created_at   TIMESTAMPTZ NOT NULL DEFAULT NOW(),\n\
             \x20   published_at TIMESTAMPTZ\n\
             );\n\
             CREATE INDEX IF NOT EXISTS idx_outbox_unpublished ON outbox_events (created_at) WHERE published_at IS NULL;\n",
        );
    }

    out
}

/* ==================== 1. Cargo.toml ==================== */

fn gen_cargo_toml(crate_name: &str) -> String {
    format!(
        "[package]\n\
         name = \"{}\"\n\
         version = \"0.1.0\"\n\
         edition = \"2021\"\n\n\
         [dependencies]\n\
         tokio = {{ version = \"1\", features = [\"rt-multi-thread\", \"macros\", \"time\", \"net\", \"signal\", \"sync\"] }}\n\
         tokio-postgres = \"0.7\"\n\
         tokio-postgres-rustls = \"0.13\"\n\
         deadpool-postgres = \"0.15\"\n\
         lapin = {{ version = \"4\", default-features = false, features = [\"tokio\", \"rustls--ring\", \"rustls-webpki-roots-certs\"] }}\n\
         hyper = {{ version = \"1\", features = [\"http1\", \"server\", \"client\"] }}\n\
         hyper-util = {{ version = \"0.1\", features = [\"tokio\", \"client-legacy\", \"http1\"] }}\n\
         hyper-rustls = {{ version = \"0.27\", default-features = false, features = [\"ring\", \"http1\", \"webpki-roots\", \"native-tokio\"] }}\n\
         rustls = {{ version = \"0.23\", default-features = false, features = [\"ring\", \"std\", \"tls12\"] }}\n\
         webpki-roots = \"0.26\"\n\
         http-body-util = \"0.1\"\n\
         bytes = \"1\"\n\
         compact_str = \"0.10\"\n\
         ring = \"0.17\"\n\
         serde_json = \"1\"\n\
         tracing = \"0.1\"\n\
         tracing-subscriber = {{ version = \"0.3\", features = [\"env-filter\", \"json\"] }}\n\n\
         [profile.release]\n\
         opt-level = 3\n\
         lto = \"thin\"\n\
         panic = \"abort\"\n\
         strip = \"symbols\"\n",
        crate_name
    )
}

fn gen_cargo_config_toml() -> String {
    "# Fast local dev builds: run `cargo +nightly build` with Cranelift via:\n\
     #   RUSTFLAGS=\"-Zcodegen-backend=cranelift -Clink-arg=-fuse-ld=lld\" cargo +nightly build\n\
     [target.x86_64-unknown-linux-gnu]\n\
     rustflags = [\"-C\", \"link-arg=-fuse-ld=lld\"]\n"
        .to_string()
}

/* ==================== 2. Auto-Parallelization Analyzer ==================== */

struct CalleeEffects {
    reads: HashSet<String>,
    writes: HashSet<String>,
}

fn collect_callee_effects(spec: &Spec, callee_name: &str) -> CalleeEffects {
    let mut eff = CalleeEffects {
        reads: HashSet::new(),
        writes: HashSet::new(),
    };
    if let Some(act) = spec.actions.iter().find(|a| a.name == callee_name) {
        let param_res: Vec<(String, String)> = act
            .params
            .iter()
            .filter_map(|p| {
                if let ValueType::Resource { name, .. } = &p.ty {
                    Some((p._name.clone(), name.clone()))
                } else {
                    None
                }
            })
            .collect();
        for br in &act.branches {
            scan_stmt_effects(&br.body, &param_res, &mut eff);
        }
    }
    eff
}

fn scan_stmt_effects(stmts: &[Stmt], param_res: &[(String, String)], eff: &mut CalleeEffects) {
    for st in stmts {
        match &st.kind {
            StmtKind::Assign { target_name, .. } => {
                if let Some((_, rname)) = param_res.iter().find(|(p, _)| p == target_name) {
                    eff.writes.insert(rname.clone());
                } else {
                    eff.writes.insert(target_name.clone());
                }
            }
            StmtKind::Create { res_name, .. } | StmtKind::Upsert { res_name, .. } => {
                eff.writes.insert(res_name.clone());
            }
            StmtKind::Delete { target_name, .. } => {
                if let Some((_, rname)) = param_res.iter().find(|(p, _)| p == target_name) {
                    eff.writes.insert(rname.clone());
                } else {
                    eff.writes.insert(target_name.clone());
                }
            }
            StmtKind::Query { res_name, .. } => {
                eff.reads.insert(res_name.clone());
            }
            StmtKind::ForQuery { res_name, body, .. } => {
                eff.reads.insert(res_name.clone());
                scan_stmt_effects(body, param_res, eff);
            }
            StmtKind::Tx { body, .. } => scan_stmt_effects(body, param_res, eff),
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                scan_stmt_effects(then_body, param_res, eff);
                scan_stmt_effects(else_body, param_res, eff);
            }
            _ => {}
        }
    }
}

fn expr_uses_any(e: &Expr, names: &HashSet<String>) -> bool {
    match &e.kind {
        ExprKind::Ident { name, .. } => names.contains(name),
        ExprKind::Field { target, .. } => expr_uses_any(target, names),
        ExprKind::Unary { operand, .. } => expr_uses_any(operand, names),
        ExprKind::Binary { lhs, rhs, .. } => expr_uses_any(lhs, names) || expr_uses_any(rhs, names),
        ExprKind::InGroup { actor, .. } => expr_uses_any(actor, names),
        ExprKind::RelCall { arg0, arg1, .. } => {
            expr_uses_any(arg0, names) || expr_uses_any(arg1, names)
        }
        ExprKind::Quant { body, .. } => expr_uses_any(body, names),
        _ => false,
    }
}

fn parallel_call_batch_len(spec: &Spec, stmts: &[Stmt], start: usize) -> usize {
    let mut bound_vars: HashSet<String> = HashSet::new();
    let mut batch_reads: HashSet<String> = HashSet::new();
    let mut batch_writes: HashSet<String> = HashSet::new();
    let mut has_required_call = false;
    let mut count = 0;

    for st in &stmts[start..] {
        let (var_opt, callee, args, is_be) = match &st.kind {
            StmtKind::Call {
                callee,
                args,
                best_effort,
                ..
            } => {
                let ca = spec.actions.iter().find(|a| a.name == *callee);
                let be = *best_effort || ca.is_some_and(|a| a.best_effort);
                (None, callee.as_str(), args.as_slice(), be)
            }
            StmtKind::LetCall {
                var_name,
                callee,
                args,
                best_effort,
                ..
            } => {
                let ca = spec.actions.iter().find(|a| a.name == *callee);
                let be = *best_effort || ca.is_some_and(|a| a.best_effort);
                (Some(var_name.as_str()), callee.as_str(), args.as_slice(), be)
            }
            _ => break,
        };

        if args.iter().any(|a| expr_uses_any(a, &bound_vars)) {
            break;
        }
        let eff = collect_callee_effects(spec, callee);
        let conflicts = eff
            .writes
            .iter()
            .any(|w| batch_writes.contains(w) || batch_reads.contains(w))
            || eff.reads.iter().any(|r| batch_writes.contains(r));
        if conflicts {
            break;
        }
        if has_required_call && !is_be && !eff.writes.is_empty() {
            break;
        }

        if let Some(v) = var_opt {
            bound_vars.insert(v.to_string());
        }
        batch_reads.extend(eff.reads);
        batch_writes.extend(eff.writes);
        if !is_be {
            has_required_call = true;
        }
        count += 1;
    }

    if count >= 2 { count } else { 0 }
}

/* ==================== 3. Fused Compiled Engine (src/lib.rs) ==================== */

fn gen_fused_lib_rs(spec: &Spec, crate_name: &str) -> String {
    let mut out = String::new();
    out.push_str(
        "// Compiled by bspec-rs (fused native Tokio + hyper + tokio-postgres + lapin + OTel/Prometheus).\n\
         // Machine-generated IR — zero trait indirection, zero vtables, prepared SQL, keep-alive HTTP.\n\
         #![allow(unused_variables, unused_mut, unused_assignments, dead_code, unused_parens, unused_imports, clippy::all)]\n\n\
         use std::borrow::Cow;\n\
         use std::collections::HashMap;\n\
         use std::convert::Infallible;\n\
         use std::fmt;\n\
         use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};\n\
         use std::sync::Arc;\n\
         use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};\n\
         use bytes::Bytes;\n\
         use compact_str::{format_compact, CompactString};\n\
         use deadpool_postgres::{Object, Pool};\n\
         use http_body_util::{BodyExt, Full};\n\
         use hyper::body::Incoming;\n\
         use hyper::{Method, Request, Response, StatusCode};\n\
         use hyper_rustls::{HttpsConnector, HttpsConnectorBuilder};\n\
         use hyper_util::client::legacy::connect::HttpConnector;\n\
         use hyper_util::client::legacy::Client;\n\
         use hyper_util::rt::TokioExecutor;\n\
         use ring::hmac;\n\
         use ring::signature::{self, RsaPublicKeyComponents, UnparsedPublicKey};\n\
         use lapin::options::*;\n\
         use lapin::types::{AMQPValue, FieldTable, ShortString};\n\
         use lapin::{BasicProperties, Channel, ExchangeKind};\n\
         use tokio::sync::RwLock;\n\
         use tokio_postgres::types::ToSql;\n\n",
    );

    // Compact #[repr(u8)] Group enum with const `implies`
    out.push_str("#[repr(u8)]\n#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\npub enum Group {\n");
    if spec.groups.is_empty() {
        out.push_str("    None = 0,\n");
    } else {
        for (i, g) in spec.groups.iter().enumerate() {
            out.push_str(&format!("    {} = {},\n", to_pascal(&g.name), i));
        }
    }
    out.push_str("}\n\nimpl Group {\n    #[inline(always)]\n    pub const fn implies(self, ancestor: Group) -> bool {\n");
    out.push_str("        if (self as u8) == (ancestor as u8) { return true; }\n");
    if !spec.groups.is_empty() {
        out.push_str("        match self {\n");
        for (ci, cg) in spec.groups.iter().enumerate() {
            let mut ancs = Vec::new();
            for (ai, ag) in spec.groups.iter().enumerate() {
                if ci != ai && spec.group_closure[ci][ai] {
                    ancs.push(format!("Group::{}", to_pascal(&ag.name)));
                }
            }
            if !ancs.is_empty() {
                out.push_str(&format!(
                    "            Group::{} => matches!(ancestor, {}),\n",
                    to_pascal(&cg.name),
                    ancs.join(" | ")
                ));
            }
        }
        out.push_str("            _ => false,\n        }\n");
    } else {
        out.push_str("        false\n");
    }
    out.push_str("    }\n\n    #[inline]\n    pub fn from_name(s: &str) -> Option<Self> {\n        match s {\n");
    for g in &spec.groups {
        out.push_str(&format!(
            "            \"{}\" => Some(Self::{}),\n",
            g.name,
            to_pascal(&g.name)
        ));
    }
    out.push_str("            _ => None,\n        }\n    }\n}\n\n");

    // System constants + flat SystemUrls struct (zero HashMap lookup!)
    for s in &spec.systems {
        out.push_str(&format!(
            "pub const SYSTEM_{}: &str = \"{}\";\n",
            to_screaming(&s.name),
            s.name
        ));
    }
    out.push_str("\n#[derive(Clone, Default)]\npub struct SystemUrls {\n");
    out.push_str("    pub default_base: String,\n");
    for s in &spec.systems {
        out.push_str(&format!("    pub {}: String,\n", to_snake(&s.name)));
    }
    out.push_str("}\n\nimpl SystemUrls {\n    pub fn from_env() -> Self {\n        let default_base = std::env::var(\"DOWNSTREAM_BASE_URL\").unwrap_or_else(|_| \"http://127.0.0.1:8081\".to_string());\n        Self {\n");
    for s in &spec.systems {
        out.push_str(&format!(
            "            {}: std::env::var(\"{}_URL\").unwrap_or_else(|_| default_base.clone()),\n",
            to_snake(&s.name),
            to_screaming(&s.name)
        ));
    }
    out.push_str("            default_base,\n        }\n    }\n}\n\n");

    // Resources (#[repr(u8)] states, structs, PII-redacted Debug, #[inline(always)] validate & decode)
    for (ridx, r) in spec.resources.iter().enumerate() {
        let rp = to_pascal(&r.name);
        let rs = to_snake(&r.name);
        if !r.states.is_empty() {
            out.push_str(&format!(
                "#[repr(u8)]\n#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\npub enum {}State {{\n",
                rp
            ));
            for (si, st) in r.states.iter().enumerate() {
                out.push_str(&format!("    {} = {},\n", to_pascal(st), si));
            }
            out.push_str("}\n\n");
            let def = r
                .initial_state
                .as_deref()
                .unwrap_or_else(|| r.states[0].as_str());
            out.push_str(&format!(
                "impl Default for {}State {{ #[inline(always)] fn default() -> Self {{ Self::{} }} }}\n",
                rp,
                to_pascal(def)
            ));
            out.push_str(&format!(
                "impl {}State {{\n    #[inline(always)]\n    pub const fn as_str(self) -> &'static str {{\n        match self {{\n",
                rp
            ));
            for st in &r.states {
                out.push_str(&format!("            Self::{} => \"{}\",\n", to_pascal(st), st));
            }
            out.push_str("        }\n    }\n    #[inline(always)]\n    pub fn from_db(s: &str) -> Self {\n        match s {\n");
            for st in &r.states {
                out.push_str(&format!("            \"{}\" => Self::{},\n", st, to_pascal(st)));
            }
            out.push_str("            _ => Self::default(),\n        }\n    }\n}\n\n");
        }

        out.push_str(&format!(
            "#[derive(Clone, Default, PartialEq, Eq)]\npub struct {} {{\n    pub id: CompactString,\n",
            rp
        ));
        if !r.states.is_empty() {
            out.push_str(&format!("    pub state: {}State,\n", rp));
        }
        for f in &r.fields {
            out.push_str(&format!(
                "    pub {}: {},\n",
                to_snake(&f.name),
                rust_field_type(&f.ty)
            ));
        }
        out.push_str("    pub version: i64,\n}\n\n");

        // PII-redacted Debug
        out.push_str(&format!(
            "impl fmt::Debug for {} {{\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{\n        f.debug_struct(\"{}\").field(\"id\", &self.id)",
            rp, rp
        ));
        if !r.states.is_empty() {
            out.push_str(".field(\"state\", &self.state)");
        }
        for f in &r.fields {
            if f.is_pii {
                out.push_str(&format!(".field(\"{}\", &\"[REDACTED]\")", f.name));
            } else {
                out.push_str(&format!(".field(\"{}\", &self.{})", f.name, to_snake(&f.name)));
            }
        }
        out.push_str(".finish()\n    }\n}\n\n");

        // Compiled invariant validator + row decoder
        out.push_str(&format!("impl {} {{\n    #[inline(always)]\n    pub fn validate(&self) -> bool {{\n", rp));
        for rule in &spec.rules {
            if let ExprKind::Quant {
                is_forall: true,
                var_name,
                res_idx: Some(rr),
                body,
                ..
            } = &rule.body.kind
            {
                if *rr == ridx {
                    if let Some(cond_rs) = emit_rule_expr(body, var_name, r, spec) {
                        out.push_str(&format!("        if !({}) {{ return false; }}\n", cond_rs));
                    }
                }
            }
        }
        out.push_str("        true\n    }\n\n    #[inline(always)]\n    pub fn from_row(row: &tokio_postgres::Row) -> Self {\n        Self {\n            id: CompactString::new(row.get::<_, &str>(\"id\")),\n");
        if !r.states.is_empty() {
            out.push_str(&format!(
                "            state: {}State::from_db(row.get::<_, &str>(\"state\")),\n",
                rp
            ));
        }
        for f in &r.fields {
            if is_compact_str_field(&f.ty) {
                out.push_str(&format!(
                    "            {}: CompactString::new(row.get::<_, &str>(\"{}\")),\n",
                    to_snake(&f.name),
                    to_sql_ident(&f.name)
                ));
            } else {
                out.push_str(&format!(
                    "            {}: row.get::<_, {}>(\"{}\"),\n",
                    to_snake(&f.name),
                    rust_owned_type(&f.ty, false),
                    to_sql_ident(&f.name)
                ));
            }
        }
        out.push_str("            version: row.get::<_, i64>(\"version\"),\n        }\n    }\n}\n\n");
        let _ = rs;
    }

    // Compact #[repr(u8)] Action outcomes + results + HTTP status mapping
    for act in &spec.actions {
        let ap = to_pascal(&act.name);
        out.push_str(&format!(
            "#[repr(u8)]\n#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\npub enum {}Outcome {{\n",
            ap
        ));
        let mut seen = HashSet::new();
        let mut idx_u8 = 0u8;
        let mut cats = Vec::new();
        for br in &act.branches {
            let cname = br.category.as_str().to_string();
            if seen.insert(cname.clone()) {
                out.push_str(&format!("    {} = {},\n", to_pascal(&cname), idx_u8));
                cats.push(br.category.clone());
                idx_u8 += 1;
            }
        }
        out.push_str("}\n\n");
        out.push_str(&format!(
            "impl {}Outcome {{\n    #[inline(always)]\n    pub const fn http_status(self) -> StatusCode {{\n        match self {{\n",
            ap
        ));
        for c in &cats {
            let cp = to_pascal(c.as_str());
            let code = match c {
                ErrorCategory::Ok => "StatusCode::OK",
                ErrorCategory::Unauthorized => "StatusCode::FORBIDDEN",
                ErrorCategory::NotFound => "StatusCode::NOT_FOUND",
                ErrorCategory::ConcurrencyConflict | ErrorCategory::DuplicateRequest => {
                    "StatusCode::CONFLICT"
                }
                ErrorCategory::InvalidState | ErrorCategory::RuleViolation | ErrorCategory::Fault(_) => {
                    "StatusCode::UNPROCESSABLE_ENTITY"
                }
                ErrorCategory::Timeout => "StatusCode::GATEWAY_TIMEOUT",
                ErrorCategory::ResourceUnavailable => "StatusCode::SERVICE_UNAVAILABLE",
            };
            out.push_str(&format!("            Self::{} => {},\n", cp, code));
        }
        out.push_str("        }\n    }\n}\n\n");

        out.push_str(&format!("#[derive(Debug, Clone)]\npub struct {}Result {{\n    pub outcome: {}Outcome,\n", ap, ap));
        if let Some(ref rt) = act.return_type {
            out.push_str(&format!("    pub value: Option<{}>,\n", rust_owned_type(rt, true)));
        }
        out.push_str("}\n\n");
    }

    // Internal Tx failure tag (compact, zero heap allocation on hot path)
    out.push_str(
        "#[repr(u8)]\n#[derive(Debug, Clone, Copy, PartialEq, Eq)]\nenum TxFail {\n\
         \x20   Conflict = 0,\n\
         \x20   Rule = 1,\n\
         \x20   Db = 2,\n\
         }\n\n",
    );

    // Event queue list
    out.push_str("pub const SPEC_EVENT_QUEUES: &[&str] = &[\n");
    for ev in &spec.events {
        out.push_str(&format!("    \"{}\",\n", ev.name));
    }
    out.push_str("];\n\n");

    // Lock-free atomic Prometheus metrics (1 relaxed atomic add per request, zero mutexes)
    out.push_str("#[derive(Default)]\npub struct Metrics {\n");
    out.push_str("    pub http_inflight: AtomicI64,\n");
    out.push_str("    pub events_inflight: AtomicI64,\n");
    out.push_str("    pub events_ok: AtomicU64,\n");
    out.push_str("    pub events_err: AtomicU64,\n");
    out.push_str("    pub outbox_published: AtomicU64,\n");
    for act in &spec.actions {
        let asn = to_sql_ident(&act.name);
        out.push_str(&format!(
            "    pub act_{}_ok: AtomicU64,\n    pub act_{}_err: AtomicU64,\n    pub act_{}_us_sum: AtomicU64,\n",
            asn, asn, asn
        ));
    }
    out.push_str("}\n\nimpl Metrics {\n    pub fn render_prometheus(&self) -> String {\n");
    out.push_str("        use std::fmt::Write;\n        let mut s = String::with_capacity(2048);\n");
    out.push_str(
        "        let _ = writeln!(s, \"# TYPE http_requests_inflight gauge\\nhttp_requests_inflight {}\", self.http_inflight.load(Ordering::Relaxed));\n\
         \x20       let _ = writeln!(s, \"# TYPE amqp_events_inflight gauge\\namqp_events_inflight {}\", self.events_inflight.load(Ordering::Relaxed));\n\
         \x20       let _ = writeln!(s, \"# TYPE amqp_events_processed_total counter\\namqp_events_processed_total{{status=\\\"ok\\\"}} {}\\namqp_events_processed_total{{status=\\\"err\\\"}} {}\", self.events_ok.load(Ordering::Relaxed), self.events_err.load(Ordering::Relaxed));\n\
         \x20       let _ = writeln!(s, \"# TYPE outbox_events_published_total counter\\noutbox_events_published_total {}\", self.outbox_published.load(Ordering::Relaxed));\n\
         \x20       let _ = writeln!(s, \"# TYPE bspec_action_requests_total counter\");\n\
         \x20       let _ = writeln!(s, \"# TYPE bspec_action_duration_microseconds_sum counter\");\n",
    );
    for act in &spec.actions {
        let asn = to_sql_ident(&act.name);
        out.push_str(&format!(
            "        let _ = writeln!(s, \"bspec_action_requests_total{{{{action=\\\"{}\\\",status=\\\"ok\\\"}}}} {}\", self.act_{}_ok.load(Ordering::Relaxed));\n\
             \x20       let _ = writeln!(s, \"bspec_action_requests_total{{{{action=\\\"{}\\\",status=\\\"err\\\"}}}} {}\", self.act_{}_err.load(Ordering::Relaxed));\n\
             \x20       let _ = writeln!(s, \"bspec_action_duration_microseconds_sum{{{{action=\\\"{}\\\"}}}} {}\", self.act_{}_us_sum.load(Ordering::Relaxed));\n",
            act.name, "{}", asn, act.name, "{}", asn, act.name, "{}", asn
        ));
    }
    out.push_str("        s\n    }\n}\n\n");

    // Fast lock-free W3C Trace ID / Span ID generator + task-local traceparent & verified JWT groups
    out.push_str(&format!(
        "tokio::task_local! {{\n\
         \x20   pub static TRACEPARENT: TraceCtx;\n\
         \x20   pub static JWT_GROUPS: Vec<Group>;\n\
         }}\n\n\
         /// Supported JWT signature algorithms (verified directly via `ring`).\n\
         #[derive(Clone, Copy, Debug, PartialEq, Eq)]\n\
         pub enum JwtAlg {{\n\
         \x20   RS256, RS384, RS512, PS256, PS384, PS512, ES256, ES384, EdDSA, HS256,\n\
         }}\n\n\
         impl JwtAlg {{\n\
         \x20   pub fn parse(s: &str) -> Option<Self> {{\n\
         \x20       match s {{\n\
         \x20           \"RS256\" => Some(Self::RS256),\n\
         \x20           \"RS384\" => Some(Self::RS384),\n\
         \x20           \"RS512\" => Some(Self::RS512),\n\
         \x20           \"PS256\" => Some(Self::PS256),\n\
         \x20           \"PS384\" => Some(Self::PS384),\n\
         \x20           \"PS512\" => Some(Self::PS512),\n\
         \x20           \"ES256\" => Some(Self::ES256),\n\
         \x20           \"ES384\" => Some(Self::ES384),\n\
         \x20           \"EdDSA\" => Some(Self::EdDSA),\n\
         \x20           \"HS256\" => Some(Self::HS256),\n\
         \x20           _ => None,\n\
         \x20       }}\n\
         \x20   }}\n\
         }}\n\n\
         #[derive(Clone, Debug)]\n\
         pub enum JwkKey {{\n\
         \x20   Rsa {{ n: Vec<u8>, e: Vec<u8> }},\n\
         \x20   Ec {{ point: Vec<u8> }},\n\
         \x20   Ed25519(Vec<u8>),\n\
         \x20   Oct(Vec<u8>),\n\
         }}\n\n\
         impl JwkKey {{\n\
         \x20   fn from_jwk_value(v: &serde_json::Value) -> Option<Self> {{\n\
         \x20       match v.get(\"kty\")?.as_str()? {{\n\
         \x20           \"RSA\" => {{\n\
         \x20               let n = base64url_decode(v.get(\"n\")?.as_str()?)?;\n\
         \x20               let e = base64url_decode(v.get(\"e\")?.as_str()?)?;\n\
         \x20               Some(Self::Rsa {{ n, e }})\n\
         \x20           }}\n\
         \x20           \"EC\" => {{\n\
         \x20               let x = base64url_decode(v.get(\"x\")?.as_str()?)?;\n\
         \x20               let y = base64url_decode(v.get(\"y\")?.as_str()?)?;\n\
         \x20               let mut point = Vec::with_capacity(1 + x.len() + y.len());\n\
         \x20               point.push(0x04);\n\
         \x20               point.extend_from_slice(&x);\n\
         \x20               point.extend_from_slice(&y);\n\
         \x20               Some(Self::Ec {{ point }})\n\
         \x20           }}\n\
         \x20           \"OKP\" if v.get(\"crv\").and_then(|c| c.as_str()) == Some(\"Ed25519\") => {{\n\
         \x20               Some(Self::Ed25519(base64url_decode(v.get(\"x\")?.as_str()?)?))\n\
         \x20           }}\n\
         \x20           \"oct\" => Some(Self::Oct(base64url_decode(v.get(\"k\")?.as_str()?)?)),\n\
         \x20           _ => None,\n\
         \x20       }}\n\
         \x20   }}\n\n\
         \x20   fn verify(&self, alg: JwtAlg, msg: &[u8], sig: &[u8]) -> bool {{\n\
         \x20       match (self, alg) {{\n\
         \x20           (Self::Rsa {{ n, e }}, JwtAlg::RS256) => RsaPublicKeyComponents {{ n, e }}.verify(&signature::RSA_PKCS1_2048_8192_SHA256, msg, sig).is_ok(),\n\
         \x20           (Self::Rsa {{ n, e }}, JwtAlg::RS384) => RsaPublicKeyComponents {{ n, e }}.verify(&signature::RSA_PKCS1_2048_8192_SHA384, msg, sig).is_ok(),\n\
         \x20           (Self::Rsa {{ n, e }}, JwtAlg::RS512) => RsaPublicKeyComponents {{ n, e }}.verify(&signature::RSA_PKCS1_2048_8192_SHA512, msg, sig).is_ok(),\n\
         \x20           (Self::Rsa {{ n, e }}, JwtAlg::PS256) => RsaPublicKeyComponents {{ n, e }}.verify(&signature::RSA_PSS_2048_8192_SHA256, msg, sig).is_ok(),\n\
         \x20           (Self::Rsa {{ n, e }}, JwtAlg::PS384) => RsaPublicKeyComponents {{ n, e }}.verify(&signature::RSA_PSS_2048_8192_SHA384, msg, sig).is_ok(),\n\
         \x20           (Self::Rsa {{ n, e }}, JwtAlg::PS512) => RsaPublicKeyComponents {{ n, e }}.verify(&signature::RSA_PSS_2048_8192_SHA512, msg, sig).is_ok(),\n\
         \x20           (Self::Ec {{ point }}, JwtAlg::ES256) => UnparsedPublicKey::new(&signature::ECDSA_P256_SHA256_FIXED, point).verify(msg, sig).is_ok(),\n\
         \x20           (Self::Ec {{ point }}, JwtAlg::ES384) => UnparsedPublicKey::new(&signature::ECDSA_P384_SHA384_FIXED, point).verify(msg, sig).is_ok(),\n\
         \x20           (Self::Ed25519(pk), JwtAlg::EdDSA) => UnparsedPublicKey::new(&signature::ED25519, pk).verify(msg, sig).is_ok(),\n\
         \x20           (Self::Oct(secret), JwtAlg::HS256) => hmac::verify(&hmac::Key::new(hmac::HMAC_SHA256, secret), msg, sig).is_ok(),\n\
         \x20           _ => false,\n\
         \x20       }}\n\
         \x20   }}\n\
         }}\n\n\
         fn base64url_decode(input: &str) -> Option<Vec<u8>> {{\n\
         \x20   let b = input.trim_end_matches('=').as_bytes();\n\
         \x20   if b.len() % 4 == 1 {{ return None; }}\n\
         \x20   #[inline(always)]\n\
         \x20   fn val(c: u8) -> Option<u8> {{\n\
         \x20       match c {{\n\
         \x20           b'A'..=b'Z' => Some(c - b'A'),\n\
         \x20           b'a'..=b'z' => Some(c - b'a' + 26),\n\
         \x20           b'0'..=b'9' => Some(c - b'0' + 52),\n\
         \x20           b'-' | b'+' => Some(62),\n\
         \x20           b'_' | b'/' => Some(63),\n\
         \x20           _ => None,\n\
         \x20       }}\n\
         \x20   }}\n\
         \x20   let mut out = Vec::with_capacity((b.len() * 3) / 4);\n\
         \x20   let mut chunks = b.chunks_exact(4);\n\
         \x20   for ch in &mut chunks {{\n\
         \x20       let (a, b0, c, d) = (val(ch[0])?, val(ch[1])?, val(ch[2])?, val(ch[3])?);\n\
         \x20       out.push((a << 2) | (b0 >> 4));\n\
         \x20       out.push((b0 << 4) | (c >> 2));\n\
         \x20       out.push((c << 6) | d);\n\
         \x20   }}\n\
         \x20   let rem = chunks.remainder();\n\
         \x20   if rem.len() == 2 {{\n\
         \x20       let (a, b0) = (val(rem[0])?, val(rem[1])?);\n\
         \x20       out.push((a << 2) | (b0 >> 4));\n\
         \x20   }} else if rem.len() == 3 {{\n\
         \x20       let (a, b0, c) = (val(rem[0])?, val(rem[1])?, val(rem[2])?);\n\
         \x20       out.push((a << 2) | (b0 >> 4));\n\
         \x20       out.push((b0 << 4) | (c >> 2));\n\
         \x20   }}\n\
         \x20   Some(out)\n\
         }}\n\n\
         /// Flexible OIDC / JWT + JWKS configuration loaded from environment variables.\n\
         #[derive(Clone, Debug)]\n\
         pub struct OidcConfig {{\n\
         \x20   pub enabled: bool,\n\
         \x20   pub issuer: Option<String>,\n\
         \x20   pub jwks_uri: Option<String>,\n\
         \x20   pub audiences: Vec<String>,\n\
         \x20   pub algorithms: Vec<JwtAlg>,\n\
         \x20   pub actor_claim: String,\n\
         \x20   pub groups_claim: String,\n\
         \x20   pub leeway_secs: u64,\n\
         \x20   pub refresh_secs: u64,\n\
         \x20   pub dev_allow_x_actor: bool,\n\
         }}\n\n\
         impl OidcConfig {{\n\
         \x20   pub fn from_env() -> Self {{\n\
         \x20       let issuer = std::env::var(\"OIDC_ISSUER\").ok().filter(|s| !s.is_empty());\n\
         \x20       let jwks_uri = std::env::var(\"OIDC_JWKS_URI\").ok().filter(|s| !s.is_empty());\n\
         \x20       let enabled = std::env::var(\"OIDC_ENABLED\")\n\
         \x20           .map(|v| v == \"true\" || v == \"1\")\n\
         \x20           .unwrap_or_else(|_| issuer.is_some() || jwks_uri.is_some());\n\
         \x20       let audiences = std::env::var(\"OIDC_AUDIENCE\")\n\
         \x20           .unwrap_or_default()\n\
         \x20           .split(',')\n\
         \x20           .map(|s| s.trim().to_string())\n\
         \x20           .filter(|s| !s.is_empty())\n\
         \x20           .collect();\n\
         \x20       let algorithms = std::env::var(\"OIDC_ALGORITHMS\")\n\
         \x20           .unwrap_or_else(|_| \"RS256,ES256\".to_string())\n\
         \x20           .split(',')\n\
         \x20           .filter_map(|s| JwtAlg::parse(s.trim()))\n\
         \x20           .collect();\n\
         \x20       Self {{\n\
         \x20           enabled,\n\
         \x20           issuer,\n\
         \x20           jwks_uri,\n\
         \x20           audiences,\n\
         \x20           algorithms,\n\
         \x20           actor_claim: std::env::var(\"OIDC_ACTOR_CLAIM\").unwrap_or_else(|_| \"sub\".to_string()),\n\
         \x20           groups_claim: std::env::var(\"OIDC_GROUPS_CLAIM\").unwrap_or_else(|_| \"groups\".to_string()),\n\
         \x20           leeway_secs: std::env::var(\"OIDC_LEEWAY_SECS\").ok().and_then(|s| s.parse().ok()).unwrap_or(30),\n\
         \x20           refresh_secs: std::env::var(\"OIDC_JWKS_REFRESH_SECS\").ok().and_then(|s| s.parse().ok()).unwrap_or(300),\n\
         \x20           dev_allow_x_actor: std::env::var(\"OIDC_DEV_ALLOW_X_ACTOR\").map(|v| v == \"true\" || v == \"1\").unwrap_or(!enabled),\n\
         \x20       }}\n\
         \x20   }}\n\
         }}\n\n\
         pub struct OidcVerifier {{\n\
         \x20   pub cfg: OidcConfig,\n\
         \x20   keys: RwLock<HashMap<String, JwkKey>>,\n\
         \x20   resolved_jwks_uri: RwLock<Option<String>>,\n\
         \x20   last_refresh_unix: AtomicU64,\n\
         }}\n\n\
         impl OidcVerifier {{\n\
         \x20   pub fn new(cfg: OidcConfig) -> Self {{\n\
         \x20       let initial_uri = cfg.jwks_uri.clone();\n\
         \x20       Self {{\n\
         \x20           cfg,\n\
         \x20           keys: RwLock::new(HashMap::new()),\n\
         \x20           resolved_jwks_uri: RwLock::new(initial_uri),\n\
         \x20           last_refresh_unix: AtomicU64::new(0),\n\
         \x20       }}\n\
         \x20   }}\n\n\
         \x20   pub async fn refresh_jwks(&self, http: &HttpClient) -> Result<usize, String> {{\n\
         \x20       let mut jwks_uri = self.resolved_jwks_uri.read().await.clone();\n\
         \x20       if jwks_uri.is_none() {{\n\
         \x20           if let Some(ref iss) = self.cfg.issuer {{\n\
         \x20               let disc_url = format!(\"{{}}/.well-known/openid-configuration\", iss.trim_end_matches('/'));\n\
         \x20               let req = Request::builder().method(Method::GET).uri(&disc_url).body(Full::new(Bytes::new())).map_err(|e| e.to_string())?;\n\
         \x20               let resp = tokio::time::timeout(Duration::from_secs(5), http.request(req)).await.map_err(|_| \"oidc discovery timeout\".to_string())?.map_err(|e| e.to_string())?;\n\
         \x20               let body = resp.into_body().collect().await.map_err(|e| e.to_string())?.to_bytes();\n\
         \x20               let doc: serde_json::Value = serde_json::from_slice(&body).map_err(|e| e.to_string())?;\n\
         \x20               if let Some(u) = doc.get(\"jwks_uri\").and_then(|v| v.as_str()) {{\n\
         \x20                   jwks_uri = Some(u.to_string());\n\
         \x20                   *self.resolved_jwks_uri.write().await = jwks_uri.clone();\n\
         \x20               }}\n\
         \x20           }}\n\
         \x20       }}\n\
         \x20       let uri = jwks_uri.ok_or_else(|| \"no OIDC jwks_uri configured\".to_string())?;\n\
         \x20       let req = Request::builder().method(Method::GET).uri(&uri).body(Full::new(Bytes::new())).map_err(|e| e.to_string())?;\n\
         \x20       let resp = tokio::time::timeout(Duration::from_secs(5), http.request(req)).await.map_err(|_| \"jwks fetch timeout\".to_string())?.map_err(|e| e.to_string())?;\n\
         \x20       let body = resp.into_body().collect().await.map_err(|e| e.to_string())?.to_bytes();\n\
         \x20       let doc: serde_json::Value = serde_json::from_slice(&body).map_err(|e| e.to_string())?;\n\
         \x20       let keys_arr = doc.get(\"keys\").and_then(|v| v.as_array()).ok_or_else(|| \"invalid jwks: missing keys array\".to_string())?;\n\
         \x20       let mut map = HashMap::with_capacity(keys_arr.len());\n\
         \x20       for jwk in keys_arr {{\n\
         \x20           if let (Some(kid), Some(key)) = (jwk.get(\"kid\").and_then(|v| v.as_str()), JwkKey::from_jwk_value(jwk)) {{\n\
         \x20               map.insert(kid.to_string(), key);\n\
         \x20           }}\n\
         \x20       }}\n\
         \x20       let n = map.len();\n\
         \x20       *self.keys.write().await = map;\n\
         \x20       let now = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);\n\
         \x20       self.last_refresh_unix.store(now, Ordering::Relaxed);\n\
         \x20       Ok(n)\n\
         \x20   }}\n\n\
         \x20   pub fn verify_jwt_with_key(&self, token: &str, key: &JwkKey) -> Result<(String, Vec<Group>), ()> {{\n\
         \x20       let mut parts = token.split('.');\n\
         \x20       let (hdr_b64, pay_b64, sig_b64) = (parts.next().ok_or(())?, parts.next().ok_or(())?, parts.next().ok_or(())?);\n\
         \x20       if parts.next().is_some() {{ return Err(()); }}\n\
         \x20       let hdr_bytes = base64url_decode(hdr_b64).ok_or(())?;\n\
         \x20       let hdr: serde_json::Value = serde_json::from_slice(&hdr_bytes).map_err(|_| ())?;\n\
         \x20       let alg = hdr.get(\"alg\").and_then(|v| v.as_str()).and_then(JwtAlg::parse).ok_or(())?;\n\
         \x20       if !self.cfg.algorithms.contains(&alg) {{ return Err(()); }}\n\
         \x20       let sig = base64url_decode(sig_b64).ok_or(())?;\n\
         \x20       let signing_input = &token.as_bytes()[..hdr_b64.len() + 1 + pay_b64.len()];\n\
         \x20       if !key.verify(alg, signing_input, &sig) {{ return Err(()); }}\n\
         \x20       let pay_bytes = base64url_decode(pay_b64).ok_or(())?;\n\
         \x20       let claims: serde_json::Value = serde_json::from_slice(&pay_bytes).map_err(|_| ())?;\n\
         \x20       let now = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);\n\
         \x20       let exp = claims.get(\"exp\").and_then(|v| v.as_u64()).ok_or(())?;\n\
         \x20       if now > exp.saturating_add(self.cfg.leeway_secs) {{ return Err(()); }}\n\
         \x20       if let Some(nbf) = claims.get(\"nbf\").and_then(|v| v.as_u64()) {{\n\
         \x20           if now.saturating_add(self.cfg.leeway_secs) < nbf {{ return Err(()); }}\n\
         \x20       }}\n\
         \x20       if let Some(ref iss) = self.cfg.issuer {{\n\
         \x20           if claims.get(\"iss\").and_then(|v| v.as_str()) != Some(iss.as_str()) {{ return Err(()); }}\n\
         \x20       }}\n\
         \x20       if !self.cfg.audiences.is_empty() {{\n\
         \x20           let aud_ok = match claims.get(\"aud\") {{\n\
         \x20               Some(serde_json::Value::String(s)) => self.cfg.audiences.iter().any(|a| a == s),\n\
         \x20               Some(serde_json::Value::Array(arr)) => arr.iter().any(|v| v.as_str().is_some_and(|s| self.cfg.audiences.iter().any(|a| a == s))),\n\
         \x20               _ => false,\n\
         \x20           }};\n\
         \x20           if !aud_ok {{ return Err(()); }}\n\
         \x20       }}\n\
         \x20       let actor = extract_json_path(&claims, &self.cfg.actor_claim).and_then(|v| v.as_str()).ok_or(())?.to_string();\n\
         \x20       let mut groups = Vec::new();\n\
         \x20       if let Some(arr) = extract_json_path(&claims, &self.cfg.groups_claim).and_then(|v| v.as_array()) {{\n\
         \x20           for g in arr {{\n\
         \x20               if let Some(gs) = g.as_str().and_then(Group::from_name) {{\n\
         \x20                   groups.push(gs);\n\
         \x20               }}\n\
         \x20           }}\n\
         \x20       }}\n\
         \x20       Ok((actor, groups))\n\
         \x20   }}\n\n\
         \x20   pub async fn verify_bearer(&self, http: &HttpClient, token: &str) -> Result<(String, Vec<Group>), ()> {{\n\
         \x20       let hdr_b64 = token.split('.').next().ok_or(())?;\n\
         \x20       let hdr_bytes = base64url_decode(hdr_b64).ok_or(())?;\n\
         \x20       let hdr: serde_json::Value = serde_json::from_slice(&hdr_bytes).map_err(|_| ())?;\n\
         \x20       let alg = hdr.get(\"alg\").and_then(|v| v.as_str()).and_then(JwtAlg::parse).ok_or(())?;\n\
         \x20       if !self.cfg.algorithms.contains(&alg) {{ return Err(()); }}\n\
         \x20       let kid = hdr.get(\"kid\").and_then(|v| v.as_str()).unwrap_or(\"\");\n\
         \x20       let mut key = self.keys.read().await.get(kid).cloned();\n\
         \x20       if key.is_none() {{\n\
         \x20           // Rate-limited on-demand JWKS refresh on unknown kid (key rotation)\n\
         \x20           let now = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);\n\
         \x20           if now.saturating_sub(self.last_refresh_unix.load(Ordering::Relaxed)) >= 10 {{\n\
         \x20               let _ = self.refresh_jwks(http).await;\n\
         \x20               key = self.keys.read().await.get(kid).cloned();\n\
         \x20           }}\n\
         \x20       }}\n\
         \x20       let key = key.ok_or(())?;\n\
         \x20       self.verify_jwt_with_key(token, &key)\n\
         \x20   }}\n\
         }}\n\n\
         #[inline]\n\
         fn extract_json_path<'a>(v: &'a serde_json::Value, path: &str) -> Option<&'a serde_json::Value> {{\n\
         \x20   let mut cur = v;\n\
         \x20   for seg in path.split('.') {{\n\
         \x20       cur = cur.get(seg)?;\n\
         \x20   }}\n\
         \x20   Some(cur)\n\
         }}\n\n\
         static TRACE_SEQ: AtomicU64 = AtomicU64::new(1);\n\n\
         const HEX: &[u8; 16] = b\"0123456789abcdef\";\n\n\
         #[inline(always)]\n\
         fn write_hex64(mut v: u64, dst: &mut [u8]) {{\n\
         \x20   for i in (0..16).rev() {{\n\
         \x20       dst[i] = HEX[(v & 0xf) as usize];\n\
         \x20       v >>= 4;\n\
         \x20   }}\n\
         }}\n\n\
         /// Fixed-size stack W3C trace context (zero heap allocations per request).\n\
         #[derive(Clone, Copy)]\n\
         pub struct TraceCtx {{\n\
         \x20   pub trace_id: [u8; 32],\n\
         \x20   pub span_id: [u8; 16],\n\
         \x20   pub header: [u8; 55],\n\
         }}\n\n\
         impl TraceCtx {{\n\
         \x20   #[inline(always)] pub fn trace_id_str(&self) -> &str {{ std::str::from_utf8(&self.trace_id).unwrap_or(\"\") }}\n\
         \x20   #[inline(always)] pub fn span_id_str(&self) -> &str {{ std::str::from_utf8(&self.span_id).unwrap_or(\"\") }}\n\
         \x20   #[inline(always)] pub fn header_str(&self) -> &str {{ std::str::from_utf8(&self.header).unwrap_or(\"\") }}\n\
         }}\n\n\
         #[inline]\n\
         fn next_trace_and_span(incoming_tp: Option<&str>) -> TraceCtx {{\n\
         \x20   let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos() as u64).unwrap_or(0);\n\
         \x20   let seq = TRACE_SEQ.fetch_add(1, Ordering::Relaxed);\n\
         \x20   let mut span_id = [0u8; 16];\n\
         \x20   write_hex64(nanos ^ seq.wrapping_mul(0x9e3779b97f4a7c15), &mut span_id);\n\
         \x20   let mut trace_id = [0u8; 32];\n\
         \x20   let mut parsed = false;\n\
         \x20   if let Some(tp) = incoming_tp {{\n\
         \x20       let b = tp.as_bytes();\n\
         \x20       if b.len() >= 55 && &b[0..3] == b\"00-\" && b[35] == b'-' && b[3..35].iter().all(|c| c.is_ascii_hexdigit()) {{\n\
         \x20           trace_id.copy_from_slice(&b[3..35]);\n\
         \x20           parsed = true;\n\
         \x20       }}\n\
         \x20   }}\n\
         \x20   if !parsed {{\n\
         \x20       let hi = nanos.wrapping_mul(0x517cc1b727220a95) ^ seq;\n\
         \x20       let lo = seq.wrapping_mul(0x9e3779b97f4a7c15) ^ nanos.rotate_left(17);\n\
         \x20       write_hex64(hi, &mut trace_id[0..16]);\n\
         \x20       write_hex64(lo, &mut trace_id[16..32]);\n\
         \x20   }}\n\
         \x20   let mut header = [0u8; 55];\n\
         \x20   header[0..3].copy_from_slice(b\"00-\");\n\
         \x20   header[3..35].copy_from_slice(&trace_id);\n\
         \x20   header[35] = b'-';\n\
         \x20   header[36..52].copy_from_slice(&span_id);\n\
         \x20   header[52..55].copy_from_slice(b\"-01\");\n\
         \x20   TraceCtx {{ trace_id, span_id, header }}\n\
         }}\n\n\
         pub const SERVICE_NAME: &str = \"{}\";\n\n",
        crate_name
    ));

    // Concrete Fused Runtime (zero trait indirection, HTTP+HTTPS TLS via hyper-rustls!)
    out.push_str(
        "pub type HttpClient = Client<HttpsConnector<HttpConnector>, Full<Bytes>>;\n\n\
         pub struct Runtime {\n\
         \x20   pub pg: Pool,\n\
         \x20   pub amqp: Channel,\n\
         \x20   pub amqp_exchange: String,\n\
         \x20   pub http: HttpClient,\n\
         \x20   pub urls: SystemUrls,\n\
         \x20   pub oidc: OidcVerifier,\n\
         \x20   pub metrics: Metrics,\n\
         \x20   pub draining: AtomicBool,\n\
         \x20   pub otlp_endpoint: Option<String>,\n\
         }\n\n\
         impl Runtime {\n\
         \x20   pub fn new(pg: Pool, amqp: Channel, amqp_exchange: String, urls: SystemUrls, oidc_cfg: OidcConfig) -> Self {\n\
         \x20       let mut conn = HttpConnector::new();\n\
         \x20       conn.enforce_http(false);\n\
         \x20       conn.set_nodelay(true);\n\
         \x20       conn.set_keepalive(Some(Duration::from_secs(60)));\n\
         \x20       let https = HttpsConnectorBuilder::new()\n\
         \x20           .with_webpki_roots()\n\
         \x20           .https_or_http()\n\
         \x20           .enable_http1()\n\
         \x20           .wrap_connector(conn);\n\
         \x20       let http = Client::builder(TokioExecutor::new())\n\
         \x20           .pool_idle_timeout(Duration::from_secs(90))\n\
         \x20           .pool_max_idle_per_host(64)\n\
         \x20           .build(https);\n\
         \x20       let otlp_endpoint = std::env::var(\"OTEL_EXPORTER_OTLP_ENDPOINT\").ok().filter(|s| !s.is_empty());\n\
         \x20       Self { pg, amqp, amqp_exchange, http, urls, oidc: OidcVerifier::new(oidc_cfg), metrics: Metrics::default(), draining: AtomicBool::new(false), otlp_endpoint }\n\
         \x20   }\n\n\
         \x20   /// Non-blocking OTLP HTTP/JSON span export (no-op when OTEL_EXPORTER_OTLP_ENDPOINT is unset).\n\
         \x20   #[inline]\n\
         \x20   pub fn emit_otel_span(self: &Arc<Self>, tc: TraceCtx, name: &'static str, start_ns: u64, end_ns: u64, status_code: u16) {\n\
         \x20       let Some(ref ep) = self.otlp_endpoint else { return };\n\
         \x20       let url = format!(\"{}/v1/traces\", ep.trim_end_matches('/'));\n\
         \x20       let body = format!(\n\
         \x20           r#\"{{\"resourceSpans\":[{{\"resource\":{{\"attributes\":[{{\"key\":\"service.name\",\"value\":{{\"stringValue\":\"{}\"}}}}]}},\"scopeSpans\":[{{\"spans\":[{{\"traceId\":\"{}\",\"spanId\":\"{}\",\"name\":\"{}\",\"kind\":2,\"startTimeUnixNano\":\"{}\",\"endTimeUnixNano\":\"{}\",\"attributes\":[{{\"key\":\"http.status_code\",\"value\":{{\"intValue\":\"{}\"}}}}]}}]}}]}}]}}\"#,\n\
         \x20           SERVICE_NAME, tc.trace_id_str(), tc.span_id_str(), name, start_ns, end_ns, status_code\n\
         \x20       );\n\
         \x20       let http = self.http.clone();\n\
         \x20       tokio::spawn(async move {\n\
         \x20           if let Ok(req) = Request::builder().method(Method::POST).uri(url).header(\"content-type\", \"application/json\").body(Full::new(Bytes::from(body))) {\n\
         \x20               let _ = tokio::time::timeout(Duration::from_millis(500), http.request(req)).await;\n\
         \x20           }\n\
         \x20       });\n\
         \x20   }\n\n\
         \x20   /// Kubernetes readiness check: not draining + Postgres SELECT 1 + RabbitMQ connected.\n\
         \x20   pub async fn is_ready(&self) -> bool {\n\
         \x20       if self.draining.load(Ordering::Relaxed) { return false; }\n\
         \x20       if !self.amqp.status().connected() { return false; }\n\
         \x20       let Ok(conn) = tokio::time::timeout(Duration::from_millis(500), self.pg.get()).await else { return false };\n\
         \x20       let Ok(conn) = conn else { return false };\n\
         \x20       tokio::time::timeout(Duration::from_millis(500), conn.simple_query(\"SELECT 1\")).await.is_ok_and(|r| r.is_ok())\n\
         \x20   }\n\n\
         \x20   /// Declares durable RabbitMQ topic exchange, DLX/DLQs, per-event queues, and enables publisher confirms.\n\
         \x20   pub async fn setup_amqp(&self) -> Result<(), lapin::Error> {\n\
         \x20       self.amqp.confirm_select(ConfirmSelectOptions::default()).await?;\n\
         \x20       let dlx = format!(\"{}.dlx\", self.amqp_exchange);\n\
         \x20       self.amqp.exchange_declare(\n\
         \x20           self.amqp_exchange.as_str().into(),\n\
         \x20           ExchangeKind::Topic,\n\
         \x20           ExchangeDeclareOptions { durable: true, ..Default::default() },\n\
         \x20           FieldTable::default(),\n\
         \x20       ).await?;\n\
         \x20       self.amqp.exchange_declare(\n\
         \x20           dlx.as_str().into(),\n\
         \x20           ExchangeKind::Direct,\n\
         \x20           ExchangeDeclareOptions { durable: true, ..Default::default() },\n\
         \x20           FieldTable::default(),\n\
         \x20       ).await?;\n\
         \x20       for &ev in SPEC_EVENT_QUEUES {\n\
         \x20           let dlq = format!(\"{}.dlq\", ev);\n\
         \x20           self.amqp.queue_declare(dlq.as_str().into(), QueueDeclareOptions { durable: true, ..Default::default() }, FieldTable::default()).await?;\n\
         \x20           self.amqp.queue_bind(dlq.as_str().into(), dlx.as_str().into(), ev.into(), QueueBindOptions::default(), FieldTable::default()).await?;\n\
         \x20           let mut q_args = FieldTable::default();\n\
         \x20           q_args.insert(ShortString::from(\"x-dead-letter-exchange\"), AMQPValue::LongString(dlx.clone().into()));\n\
         \x20           q_args.insert(ShortString::from(\"x-dead-letter-routing-key\"), AMQPValue::LongString(ev.into()));\n\
         \x20           self.amqp.queue_declare(ev.into(), QueueDeclareOptions { durable: true, ..Default::default() }, q_args).await?;\n\
         \x20           self.amqp.queue_bind(ev.into(), self.amqp_exchange.as_str().into(), ev.into(), QueueBindOptions::default(), FieldTable::default()).await?;\n\
         \x20       }\n\
         \x20       Ok(())\n\
         \x20   }\n\n\
         \x20   #[inline(always)]\n\
         \x20   async fn publish_amqp(&self, event_name: &str, payload: &[u8]) -> Result<(), ()> {\n\
         \x20       let c = self.amqp.basic_publish(\n\
         \x20           self.amqp_exchange.as_str().into(),\n\
         \x20           event_name.into(),\n\
         \x20           BasicPublishOptions::default(),\n\
         \x20           payload,\n\
         \x20           BasicProperties::default().with_delivery_mode(2),\n\
         \x20       ).await.map_err(|_| ())?.await.map_err(|_| ())?;\n\
         \x20       if c.is_nack() { return Err(()); }\n\
         \x20       Ok(())\n\
         \x20   }\n\n\
         \x20   /// High-throughput SKIP LOCKED PostgreSQL -> RabbitMQ outbox relay.\n\
         \x20   pub async fn flush_outbox_batch(&self, batch_size: i64) -> Result<usize, ()> {\n\
         \x20       let conn = self.pg.get().await.map_err(|_| ())?;\n\
         \x20       conn.batch_execute(\"BEGIN\").await.map_err(|_| ())?;\n\
         \x20       let claim = conn.prepare_cached(\n\
         \x20           \"SELECT id, event_name, payload_json::text AS payload FROM outbox_events WHERE published_at IS NULL ORDER BY id LIMIT $1 FOR UPDATE SKIP LOCKED\"\n\
         \x20       ).await.map_err(|_| ())?;\n\
         \x20       let rows = conn.query(&claim, &[&batch_size]).await.map_err(|_| ())?;\n\
         \x20       if rows.is_empty() {\n\
         \x20           let _ = conn.batch_execute(\"COMMIT\").await;\n\
         \x20           return Ok(0);\n\
         \x20       }\n\
         \x20       let mut acked: Vec<i64> = Vec::with_capacity(rows.len());\n\
         \x20       for row in &rows {\n\
         \x20           let id: i64 = row.get(\"id\");\n\
         \x20           let ev: &str = row.get(\"event_name\");\n\
         \x20           let payload: &str = row.get(\"payload\");\n\
         \x20           self.publish_amqp(ev, payload.as_bytes()).await?;\n\
         \x20           acked.push(id);\n\
         \x20       }\n\
         \x20       let mark = conn.prepare_cached(\"UPDATE outbox_events SET published_at = NOW() WHERE id = ANY($1)\").await.map_err(|_| ())?;\n\
         \x20       conn.execute(&mark, &[&acked]).await.map_err(|_| ())?;\n\
         \x20       conn.batch_execute(\"COMMIT\").await.map_err(|_| ())?;\n\
         \x20       self.metrics.outbox_published.fetch_add(acked.len() as u64, Ordering::Relaxed);\n\
         \x20       Ok(acked.len())\n\
         \x20   }\n\n",
    );

    // Group membership evaluated purely from verified OIDC JWT claims (zero DB roundtrip, no actor_groups table)
    out.push_str(
        "    #[inline(always)]\n\
         \x20   fn check_group(&self, _actor: &str, group: Group) -> bool {\n\
         \x20       JWT_GROUPS.try_with(|gs| gs.iter().any(|g| g.implies(group))).unwrap_or(false)\n\
         \x20   }\n\n",
    );
    for rel in &spec.relations {
        let rsn = to_snake(&rel.name);
        let rsql = to_sql_ident(&rel.name);
        out.push_str(&format!(
            "    #[inline(always)]\n\
             \x20   async fn check_rel_{}(&self, left: &str, right: &str) -> bool {{\n\
             \x20       let Ok(conn) = self.pg.get().await else {{ return false }};\n\
             \x20       let Ok(stmt) = conn.prepare_cached(\"SELECT 1 FROM rel_{} WHERE left_id = $1 AND right_id = $2\").await else {{ return false }};\n\
             \x20       conn.query_opt(&stmt, &[&left, &right]).await.ok().flatten().is_some()\n\
             \x20   }}\n\n",
            rsn, rsql
        ));
    }

    // Fused low-level hyper HTTP keep-alive client method for every action
    for act in &spec.actions {
        let ap = to_pascal(&act.name);
        let asn = to_snake(&act.name);
        let url_field = act
            .name
            .split('.')
            .next()
            .filter(|prefix| spec.systems.iter().any(|s| s.name == *prefix))
            .map(|prefix| to_snake(prefix))
            .unwrap_or_else(|| "default_base".to_string());
        let mut sig = vec!["&self".to_string()];
        for p in &act.params {
            sig.push(format!(
                "{}: {}",
                to_snake(&p._name),
                rust_param_type(&p.ty, false)
            ));
        }
        out.push_str(&format!(
            "    #[inline]\n    async fn http_call_{}({}) -> {}Result {{\n",
            asn,
            sig.join(", "),
            ap
        ));
        let http_method = act.http_method.as_deref().unwrap_or("POST");
        let default_path = format!("/actions/{}", asn);
        let http_path_tpl = act.http_path.as_deref().unwrap_or(&default_path);
        let use_json_wire = act.http_path.is_some();

        // Build URI substituting any `{param}` path placeholders
        let mut uri_expr = format!("format!(\"{{}}{}\", self.urls.{})", http_path_tpl, url_field);
        let mut path_params: HashSet<String> = HashSet::new();
        for p in &act.params {
            let ph = format!("{{{}}}", p._name);
            if http_path_tpl.contains(&ph) {
                path_params.insert(p._name.clone());
                let pn = to_snake(&p._name);
                let val = if matches!(p.ty, ValueType::Resource { .. }) {
                    format!("{}.id.as_str()", pn)
                } else {
                    format!("&format!(\"{{}}\", {})", pn)
                };
                uri_expr = format!("{}.replace(\"{}\", {})", uri_expr, ph, val);
            }
        }

        let body_params: Vec<&ParamDecl> = act
            .params
            .iter()
            .filter(|p| !path_params.contains(&p._name))
            .collect();

        let (content_type, payload_expr) = if http_method == "GET" || http_method == "DELETE" || body_params.is_empty() {
            ("application/json", "Bytes::new()".to_string())
        } else if use_json_wire {
            let mut kv_inits = Vec::new();
            for p in &body_params {
                let pn = to_snake(&p._name);
                let v = if matches!(p.ty, ValueType::Resource { .. }) {
                    format!("serde_json::json!({}.id.as_str())", pn)
                } else {
                    format!("serde_json::json!({})", pn)
                };
                kv_inits.push(format!("\"{}\": {}", p._name, v));
            }
            (
                "application/json",
                format!(
                    "Bytes::from(serde_json::json!({{ {} }}).to_string())",
                    kv_inits.join(", ")
                ),
            )
        } else {
            let args_list: Vec<String> = body_params
                .iter()
                .map(|p| {
                    let pn = to_snake(&p._name);
                    if matches!(p.ty, ValueType::Resource { .. }) {
                        format!("{}.id", pn)
                    } else {
                        pn
                    }
                })
                .collect();
            let fmt_str = body_params
                .iter()
                .map(|p| format!("{}={{}}", p._name))
                .collect::<Vec<_>>()
                .join("&");
            (
                "application/x-www-form-urlencoded",
                format!("Bytes::from(format!(\"{}\", {}))", fmt_str, args_list.join(", ")),
            )
        };
        let ret_none = if act.return_type.is_some() {
            ", value: None"
        } else {
            ""
        };
        let timeout_oc = if act.branches.iter().any(|b| b.category == ErrorCategory::Timeout) {
            format!("{}Outcome::Timeout", ap)
        } else {
            format!("{}Outcome::ResourceUnavailable", ap)
        };
        let first_fault = act
            .branches
            .iter()
            .find_map(|b| match &b.category {
                ErrorCategory::Fault(f) => Some(format!("{}Outcome::{}", ap, to_pascal(f))),
                _ => None,
            })
            .or_else(|| {
                act.branches
                    .iter()
                    .find(|b| b.category == ErrorCategory::RuleViolation)
                    .map(|_| format!("{}Outcome::RuleViolation", ap))
            })
            .unwrap_or_else(|| format!("{}Outcome::ResourceUnavailable", ap));

        out.push_str(&format!(
            "        let uri = {};\n\
             \x20       let mut __rb = Request::builder().method(\"{}\").uri(uri).header(\"content-type\", \"{}\");\n\
             \x20       if let Ok(__tp) = TRACEPARENT.try_with(|t| *t) {{ __rb = __rb.header(\"traceparent\", __tp.header_str()); }}\n\
             \x20       let Ok(req) = __rb.body(Full::new({})) else {{\n\
             \x20           return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }};\n\
             \x20       }};\n",
            uri_expr, http_method, content_type, payload_expr, ap, ap, ret_none
        ));
        if let Some(tms) = act.timeout_ms {
            out.push_str(&format!(
                "        let resp = match tokio::time::timeout(Duration::from_millis({}), self.http.request(req)).await {{\n\
                 \x20           Ok(Ok(r)) => r,\n\
                 \x20           Err(_) => return {}Result {{ outcome: {}{} }},\n\
                 \x20           Ok(Err(_)) => return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }},\n\
                 \x20       }};\n",
                tms, ap, timeout_oc, ret_none, ap, ap, ret_none
            ));
        } else {
            out.push_str(&format!(
                "        let Ok(resp) = self.http.request(req).await else {{\n\
                 \x20           return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }};\n\
                 \x20       }};\n",
                ap, ap, ret_none
            ));
        }
        out.push_str("        match resp.status() {\n");
        if let Some(ref rt) = act.return_type {
            let parse_val = match rt {
                ValueType::Int => {
                    "let b = resp.into_body().collect().await.map(|c| c.to_bytes()).unwrap_or_default();\n\
                     \x20               let v = std::str::from_utf8(&b).ok().and_then(|s| s.trim().parse::<i64>().ok()).unwrap_or(0);\n\
                     \x20               Some(v)"
                }
                ValueType::Bool => {
                    "let b = resp.into_body().collect().await.map(|c| c.to_bytes()).unwrap_or_default();\n\
                     \x20               Some(b.as_ref() == b\"true\")"
                }
                ValueType::Resource { name, .. } => {
                    let _ = name;
                    "Some(Default::default())"
                }
                _ => {
                    "let b = resp.into_body().collect().await.map(|c| c.to_bytes()).unwrap_or_default();\n\
                     \x20               Some(String::from_utf8_lossy(&b).into_owned())"
                }
            };
            out.push_str(&format!(
                "            StatusCode::OK => {{\n                let value = {{ {} }};\n                {}Result {{ outcome: {}Outcome::Ok, value }}\n            }}\n",
                parse_val, ap, ap
            ));
        } else {
            out.push_str(&format!(
                "            StatusCode::OK => {}Result {{ outcome: {}Outcome::Ok }},\n",
                ap, ap
            ));
        }
        out.push_str(&format!(
            "            StatusCode::GATEWAY_TIMEOUT | StatusCode::REQUEST_TIMEOUT => {}Result {{ outcome: {}{} }},\n\
             \x20           StatusCode::UNPROCESSABLE_ENTITY => {}Result {{ outcome: {}{} }},\n\
             \x20           _ => {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }},\n\
             \x20       }}\n    }}\n\n",
            ap, timeout_oc, ret_none, ap, first_fault, ret_none, ap, ap, ret_none
        ));
    }

    // Fused compiled action handlers (direct PG + hyper + lapin + tokio::join!)
    for (aidx, act) in spec.actions.iter().enumerate() {
        let ap = to_pascal(&act.name);
        let asn = to_snake(&act.name);
        let ret_none = if act.return_type.is_some() {
            ", value: None"
        } else {
            ""
        };
        let perms: Vec<&PermissionDecl> = spec
            .permissions
            .iter()
            .filter(|p| p.action_idx == Some(aidx))
            .collect();

        let mut sig = vec!["&self".to_string(), "actor: &str".to_string()];
        for p in &act.params {
            sig.push(format!(
                "{}: {}",
                to_snake(&p._name),
                rust_param_type(&p.ty, true)
            ));
        }
        out.push_str(&format!(
            "    pub async fn act_{}({}) -> {}Result {{\n",
            asn,
            sig.join(", "),
            ap
        ));

        let has_timeout = act.timeout_ms.is_some();
        let ind = if let Some(tms) = act.timeout_ms {
            out.push_str(&format!(
                "        let __t = tokio::time::timeout(Duration::from_millis({}), async {{\n",
                tms
            ));
            "            "
        } else {
            "        "
        };

        // 1. Inlined permission check
        if !perms.is_empty() {
            let mut disj = Vec::new();
            for perm in &perms {
                let mut vmap = vec![(perm.param_names[0].clone(), "actor".to_string(), ValueType::Actor)];
                for (k, aparam) in act.params.iter().enumerate() {
                    if let Some(pn) = perm.param_names.get(k + 1) {
                        vmap.push((pn.clone(), to_snake(&aparam._name), aparam.ty.clone()));
                    }
                }
                disj.push(emit_fused_perm_expr(&perm.body, &vmap, spec));
            }
            out.push_str(&format!(
                "{}if !({}) {{ return {}Result {{ outcome: {}Outcome::Unauthorized{} }}; }}\n",
                ind,
                disj.join(" || "),
                ap,
                ap,
                ret_none
            ));
        }

        // 2. Inlined single-roundtrip PG idempotency check
        if let Some(ref ikey) = act.idempotency_key {
            let dup_oc = if act
                .branches
                .iter()
                .any(|b| b.category == ErrorCategory::DuplicateRequest)
            {
                format!("{}Outcome::DuplicateRequest", ap)
            } else {
                format!("{}Outcome::Ok", ap)
            };
            out.push_str(&format!(
                "{}{{\n\
                 {}    let Ok(__c) = self.pg.get().await else {{ return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }}; }};\n\
                 {}    let Ok(__s) = __c.prepare_cached(\"INSERT INTO idempotency_keys (action_name, idem_key) VALUES ($1, $2) ON CONFLICT DO NOTHING\").await else {{ return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }}; }};\n\
                 {}    match __c.execute(&__s, &[&\"{}\", &{}]).await {{\n\
                 {}        Ok(0) => return {}Result {{ outcome: {}{} }},\n\
                 {}        Ok(_) => {{}}\n\
                 {}        Err(_) => return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }},\n\
                 {}    }}\n\
                 {}}}\n",
                ind,
                ind, ap, ap, ret_none,
                ind, ap, ap, ret_none,
                ind, act.name, to_snake(ikey),
                ind, ap, dup_oc, ret_none,
                ind,
                ind, ap, ap, ret_none,
                ind,
                ind
            ));
        }

        // 3. Inlined PG advisory lock with compile-time FNV-1a 64-bit constant key
        let dlock_key = act.distributed_lock.as_deref().map(fnv1a_64_const);
        if let Some(k) = dlock_key {
            out.push_str(&format!(
                "{}let Ok(__lconn) = self.pg.get().await else {{ return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }}; }};\n\
                 {}let Ok(__ls) = __lconn.prepare_cached(\"SELECT pg_advisory_lock($1)\").await else {{ return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }}; }};\n\
                 {}if __lconn.query_one(&__ls, &[&{}i64]).await.is_err() {{ return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }}; }}\n\
                 {}let __lres: {}Result = async {{\n",
                ind, ap, ap, ret_none,
                ind, ap, ap, ret_none,
                ind, k, ap, ap, ret_none,
                ind, ap
            ));
        }

        let body_ind = if dlock_key.is_some() {
            format!("{}    ", ind)
        } else {
            ind.to_string()
        };

        let mut var_types: Vec<(String, String, ValueType, bool)> = act
            .params
            .iter()
            .map(|p| {
                let is_ref =
                    matches!(p.ty, ValueType::Resource { .. } | ValueType::Key | ValueType::Actor);
                (p._name.clone(), to_snake(&p._name), p.ty.clone(), is_ref)
            })
            .collect();

        if let Some(ok_br) = act.branches.iter().find(|b| b.category == ErrorCategory::Ok) {
            emit_fused_stmts(
                spec,
                &ap,
                act.return_type.as_ref(),
                &act.branches,
                &ok_br.body,
                &mut var_types,
                false,
                false,
                &body_ind,
                &mut out,
            );
        }

        let ends_with_ret = act
            .branches
            .iter()
            .find(|b| b.category == ErrorCategory::Ok)
            .and_then(|b| b.body.last())
            .is_some_and(|s| matches!(s.kind, StmtKind::Return { .. }));
        if !ends_with_ret {
            out.push_str(&format!(
                "{}return {}Result {{ outcome: {}Outcome::Ok{} }};\n",
                body_ind, ap, ap, ret_none
            ));
        }

        if let Some(k) = dlock_key {
            out.push_str(&format!(
                "{}}}.await;\n\
                 {}if let Ok(__us) = __lconn.prepare_cached(\"SELECT pg_advisory_unlock($1)\").await {{ let _ = __lconn.query_one(&__us, &[&{}i64]).await; }}\n\
                 {}return __lres;\n",
                ind, ind, k, ind
            ));
        }

        if has_timeout {
            let timeout_oc = if act.branches.iter().any(|b| b.category == ErrorCategory::Timeout) {
                format!("{}Outcome::Timeout", ap)
            } else {
                format!("{}Outcome::ResourceUnavailable", ap)
            };
            out.push_str(&format!(
                "        }}).await;\n\
                 \x20       __t.unwrap_or({}Result {{ outcome: {}{} }})\n",
                ap, timeout_oc, ret_none
            ));
        }
        out.push_str("    }\n\n");
    }

    // Fused Event handlers
    for ev in &spec.events {
        let esn = to_snake(&ev.name);
        let mut sig = vec!["&self".to_string()];
        for p in &ev.params {
            sig.push(format!(
                "{}: {}",
                to_snake(&p._name),
                rust_param_type(&p.ty, true)
            ));
        }
        out.push_str(&format!(
            "    pub async fn handle_event_{}({}) -> Result<(), ()> {{\n",
            esn,
            sig.join(", ")
        ));
        if let Some(p0) = ev.params.first() {
            if let ValueType::Resource {
                name: ref rname, ..
            } = p0.ty
            {
                let p0_var = to_snake(&p0._name);
                let rp = to_pascal(rname);
                out.push_str(&format!("        match {}.state {{\n", p0_var));
                for h in &ev.handlers {
                    out.push_str(&format!(
                        "            {}State::{} => {{\n",
                        rp,
                        to_pascal(&h.state_name)
                    ));
                    let mut vtypes: Vec<(String, String, ValueType, bool)> = ev
                        .params
                        .iter()
                        .map(|p| {
                            let is_ref = matches!(
                                p.ty,
                                ValueType::Resource { .. } | ValueType::Key | ValueType::Actor
                            );
                            (p._name.clone(), to_snake(&p._name), p.ty.clone(), is_ref)
                        })
                        .collect();
                    emit_fused_event_stmts(spec, &h.body, &mut vtypes, false, "                ", &mut out);
                    out.push_str("            }\n");
                }
                out.push_str("        }\n");
            }
        }
        out.push_str("        Ok(())\n    }\n\n");
    }

    // Work-stealing M:N RabbitMQ consumers (dedicated channel + basic_qos prefetch + tokio::spawn per delivery)
    out.push_str(
        "    /// Spawns one RabbitMQ consumer per spec event with `basic_qos(prefetch)` backpressure.\n\
         \x20   /// Each delivery is dispatched via `tokio::spawn` onto Tokio's M:N work-stealing runtime.\n\
         \x20   pub async fn start_event_consumers(self: &Arc<Self>, conn: &lapin::Connection, prefetch: u16) -> Result<(), lapin::Error> {\n",
    );
    for ev in &spec.events {
        let esn = to_snake(&ev.name);
        if let Some(p0) = ev.params.first() {
            if let ValueType::Resource {
                name: ref rname, ..
            } = p0.ty
            {
                let rp = to_pascal(rname);
                let tbl = to_sql_quoted(rname);
                let mut extra_decls = String::new();
                let mut ev_call_args = vec!["&mut item".to_string()];
                for (pi, ep) in ev.params.iter().enumerate().skip(1) {
                    let pname = format!("__ep_{}", pi);
                    match &ep.ty {
                        ValueType::Int => {
                            extra_decls.push_str(&format!(
                                "                            let {}: i64 = parts.next().and_then(|s| s.parse().ok()).unwrap_or(0);\n",
                                pname
                            ));
                            ev_call_args.push(pname);
                        }
                        ValueType::Bool => {
                            extra_decls.push_str(&format!(
                                "                            let {}: bool = parts.next().is_some_and(|s| s == \"true\");\n",
                                pname
                            ));
                            ev_call_args.push(pname);
                        }
                        ValueType::Resource { name: ername, .. } => {
                            let erp = to_pascal(ername);
                            extra_decls.push_str(&format!(
                                "                            let mut {} = {}::default();\n",
                                pname, erp
                            ));
                            ev_call_args.push(format!("&mut {}", pname));
                        }
                        _ => {
                            extra_decls.push_str(&format!(
                                "                            let {} = parts.next().unwrap_or(\"\");\n",
                                pname
                            ));
                            ev_call_args.push(pname);
                        }
                    }
                }
                out.push_str(&format!(
                    "        {{\n\
                     \x20           let ch = conn.create_channel().await?;\n\
                     \x20           ch.basic_qos(prefetch, BasicQosOptions::default()).await?;\n\
                     \x20           let consumer = ch.basic_consume(\"{ev_name}\".into(), \"{ev_name}_consumer\".into(), BasicConsumeOptions::default(), FieldTable::default()).await?;\n\
                     \x20           let rt_ev = Arc::clone(self);\n\
                     \x20           consumer.set_delegate(move |delivery: lapin::message::DeliveryResult| {{\n\
                     \x20               let rt = Arc::clone(&rt_ev);\n\
                     \x20               async move {{\n\
                     \x20                   let Ok(Some(delivery)) = delivery else {{ return }};\n\
                     \x20                   tokio::spawn(async move {{\n\
                     \x20                       struct EvGuard<'a>(&'a AtomicI64);\n\
                     \x20                       impl<'a> Drop for EvGuard<'a> {{ fn drop(&mut self) {{ self.0.fetch_sub(1, Ordering::Relaxed); }} }}\n\
                     \x20                       rt.metrics.events_inflight.fetch_add(1, Ordering::Relaxed);\n\
                     \x20                       let _g = EvGuard(&rt.metrics.events_inflight);\n\
                     \x20                       let raw = std::str::from_utf8(&delivery.data).unwrap_or(\"\").trim().trim_matches('\"');\n\
                     \x20                       let mut parts = raw.split('|');\n\
                     \x20                       let res_id = parts.next().unwrap_or(\"\");\n\
                     \x20                       let loaded = match rt.pg.get().await {{\n\
                     \x20                           Ok(c) => match c.prepare_cached(\"SELECT * FROM {tbl} WHERE id = $1\").await {{\n\
                     \x20                               Ok(s) => c.query_opt(&s, &[&res_id]).await.ok().flatten().map(|row| {rp}::from_row(&row)),\n\
                     \x20                               Err(_) => None,\n\
                     \x20                           }},\n\
                     \x20                           Err(_) => None,\n\
                     \x20                       }};\n\
                     \x20                       if let Some(mut item) = loaded {{\n\
                     {extra_decls}\
                     \x20                           match rt.handle_event_{esn}({call_args}).await {{\n\
                     \x20                               Ok(()) => {{\n\
                     \x20                                   rt.metrics.events_ok.fetch_add(1, Ordering::Relaxed);\n\
                     \x20                                   let _ = delivery.ack(BasicAckOptions::default()).await;\n\
                     \x20                                   tracing::info!(event = \"{ev_name}\", id = %res_id, \"event_handled\");\n\
                     \x20                               }}\n\
                     \x20                               Err(()) => {{\n\
                     \x20                                   rt.metrics.events_err.fetch_add(1, Ordering::Relaxed);\n\
                     \x20                                   // Dead-letter poison pills once redelivered; transient first failures requeue\n\
                     \x20                                   let requeue = !delivery.redelivered;\n\
                     \x20                                   let _ = delivery.nack(BasicNackOptions {{ requeue, ..Default::default() }}).await;\n\
                     \x20                                   tracing::warn!(event = \"{ev_name}\", id = %res_id, requeue = requeue, \"event_nacked\");\n\
                     \x20                               }}\n\
                     \x20                           }}\n\
                     \x20                       }} else {{\n\
                     \x20                           rt.metrics.events_err.fetch_add(1, Ordering::Relaxed);\n\
                     \x20                           let _ = delivery.nack(BasicNackOptions {{ requeue: false, ..Default::default() }}).await;\n\
                     \x20                       }}\n\
                     \x20                   }});\n\
                     \x20               }}\n\
                     \x20           }});\n\
                     \x20       }}\n",
                    ev_name = ev.name,
                    tbl = tbl,
                    rp = rp,
                    esn = esn,
                    extra_decls = extra_decls,
                    call_args = ev_call_args.join(", ")
                ));
            }
        }
    }
    out.push_str("        Ok(())\n    }\n\n");

    out.push_str("}\n\n");

    // Low-level hyper HTTP/1.1 router (single jump table — zero framework overhead!)
    out.push_str(
        "#[inline]\n\
         fn query_param<'a>(q: &'a str, key: &str) -> &'a str {\n\
         \x20   for part in q.split('&') {\n\
         \x20       if let Some((k, v)) = part.split_once('=') {\n\
         \x20           if k == key { return v; }\n\
         \x20       }\n\
         \x20   }\n\
         \x20   \"\"\n\
         }\n\n\
         pub async fn handle_http(rt: Arc<Runtime>, req: Request<Incoming>) -> Result<Response<Full<Bytes>>, Infallible> {\n\
         \x20   let method = req.method().clone();\n\
         \x20   let path = req.uri().path().to_string();\n\
         \x20   if method == Method::GET {\n\
         \x20       return Ok(match path.as_str() {\n\
         \x20           \"/health\" | \"/healthz\" => {\n\
         \x20               if rt.draining.load(Ordering::Relaxed) {\n\
         \x20                   Response::builder().status(StatusCode::SERVICE_UNAVAILABLE).body(Full::new(Bytes::from_static(b\"draining\"))).unwrap()\n\
         \x20               } else {\n\
         \x20                   Response::new(Full::new(Bytes::from_static(b\"ok\")))\n\
         \x20               }\n\
         \x20           }\n\
         \x20           \"/readyz\" => {\n\
         \x20               if rt.is_ready().await {\n\
         \x20                   Response::new(Full::new(Bytes::from_static(b\"ready\")))\n\
         \x20               } else {\n\
         \x20                   Response::builder().status(StatusCode::SERVICE_UNAVAILABLE).body(Full::new(Bytes::from_static(b\"not_ready\"))).unwrap()\n\
         \x20               }\n\
         \x20           }\n\
         \x20           \"/metrics\" => Response::builder()\n\
         \x20               .header(\"content-type\", \"text/plain; version=0.0.4; charset=utf-8\")\n\
         \x20               .body(Full::new(Bytes::from(rt.metrics.render_prometheus())))\n\
         \x20               .unwrap(),\n\
         \x20           _ => Response::builder().status(StatusCode::NOT_FOUND).body(Full::new(Bytes::new())).unwrap(),\n\
         \x20       });\n\
         \x20   }\n\
         \x20   if method != Method::POST {\n\
         \x20       return Ok(Response::builder().status(StatusCode::METHOD_NOT_ALLOWED).body(Full::new(Bytes::new())).unwrap());\n\
         \x20   }\n\
         \x20   struct InflightGuard<'a>(&'a AtomicI64);\n\
         \x20   impl<'a> Drop for InflightGuard<'a> { fn drop(&mut self) { self.0.fetch_sub(1, Ordering::Relaxed); } }\n\
         \x20   rt.metrics.http_inflight.fetch_add(1, Ordering::Relaxed);\n\
         \x20   let _inflight = InflightGuard(&rt.metrics.http_inflight);\n\
         \x20   let trace_ctx = next_trace_and_span(req.headers().get(\"traceparent\").and_then(|v| v.to_str().ok()));\n\
         \x20   let start_ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos() as u64).unwrap_or(0);\n\
         \x20   let t0 = Instant::now();\n\
         \x20   // OIDC Bearer JWT verification (with optional x-actor fallback when OIDC_DEV_ALLOW_X_ACTOR=true)\n\
         \x20   let (actor, jwt_groups) = if let Some(bearer) = req.headers().get(\"authorization\").and_then(|v| v.to_str().ok()).and_then(|s| s.strip_prefix(\"Bearer \")) {\n\
         \x20       match rt.oidc.verify_bearer(&rt.http, bearer).await {\n\
         \x20           Ok(pair) => pair,\n\
         \x20           Err(()) => return Ok(Response::builder().status(StatusCode::UNAUTHORIZED).header(\"www-authenticate\", \"Bearer\").body(Full::new(Bytes::from_static(b\"invalid_token\"))).unwrap()),\n\
         \x20       }\n\
         \x20   } else if rt.oidc.cfg.enabled && !rt.oidc.cfg.dev_allow_x_actor {\n\
         \x20       return Ok(Response::builder().status(StatusCode::UNAUTHORIZED).header(\"www-authenticate\", \"Bearer\").body(Full::new(Bytes::from_static(b\"missing_token\"))).unwrap());\n\
         \x20   } else {\n\
         \x20       let dev_actor = req.headers().get(\"x-actor\").and_then(|v| v.to_str().ok()).unwrap_or(\"\").to_string();\n\
         \x20       let dev_groups: Vec<Group> = req.headers().get(\"x-groups\").and_then(|v| v.to_str().ok()).unwrap_or(\"\").split(',').filter_map(|s| Group::from_name(s.trim())).collect();\n\
         \x20       (dev_actor, dev_groups)\n\
         \x20   };\n\
         \x20   let wants_json = req.headers().get(\"accept\").and_then(|v| v.to_str().ok()).is_some_and(|s| s.contains(\"application/json\"))\n\
         \x20       || req.headers().get(\"content-type\").and_then(|v| v.to_str().ok()).is_some_and(|s| s.contains(\"application/json\"));\n\
         \x20   let query = req.uri().query().unwrap_or(\"\").to_string();\n\
         \x20   let body_bytes = req.into_body().collect().await.map(|c| c.to_bytes()).unwrap_or_default();\n\
         \x20   let json_body: Option<serde_json::Value> = if body_bytes.first() == Some(&b'{') { serde_json::from_slice(&body_bytes).ok() } else { None };\n\
         \x20   let form = std::str::from_utf8(&body_bytes).unwrap_or(\"\");\n\
         \x20   let params = if json_body.is_none() && !form.is_empty() { form } else { query.as_str() };\n\
         \x20   let get_param = |k: &str| -> Cow<'_, str> {\n\
         \x20       if let Some(ref jb) = json_body {\n\
         \x20           if let Some(v) = jb.get(k) {\n\
         \x20               return match v {\n\
         \x20                   serde_json::Value::String(s) => Cow::Borrowed(s.as_str()),\n\
         \x20                   other => Cow::Owned(other.to_string()),\n\
         \x20               };\n\
         \x20           }\n\
         \x20       }\n\
         \x20       Cow::Borrowed(query_param(params, k))\n\
         \x20   };\n\
         \x20   match path.as_str() {\n",
    );

    for act in &spec.actions {
        let asn = to_snake(&act.name);
        let match_pat = if let Some(ref hp) = act.http_path {
            if !hp.contains('{') {
                format!("\"/actions/{}\" | \"{}\"", asn, hp)
            } else {
                format!("\"/actions/{}\"", asn)
            }
        } else {
            format!("\"/actions/{}\"", asn)
        };
        out.push_str(&format!("        {} => {{\n", match_pat));
        let mut call_args = vec!["&actor".to_string()];
        for p in &act.params {
            let pn = to_snake(&p._name);
            match &p.ty {
                ValueType::Int => {
                    out.push_str(&format!(
                        "            let {}: i64 = get_param(\"{}\").parse().unwrap_or(0);\n",
                        pn, p._name
                    ));
                    call_args.push(pn);
                }
                ValueType::Bool => {
                    out.push_str(&format!(
                        "            let {}: bool = get_param(\"{}\") == \"true\";\n",
                        pn, p._name
                    ));
                    call_args.push(pn);
                }
                ValueType::Resource { name: rname, .. } => {
                    let rp = to_pascal(rname);
                    let tbl = to_sql_quoted(rname);
                    out.push_str(&format!(
                        "            let __id_{} = get_param(\"{}\");\n\
                         \x20           let __id_{}_s = __id_{}.as_ref();\n\
                         \x20           let mut {} = match rt.pg.get().await {{\n\
                         \x20               Ok(c) => match c.prepare_cached(\"SELECT * FROM {} WHERE id = $1\").await {{\n\
                         \x20                   Ok(s) => match c.query_opt(&s, &[&__id_{}_s]).await {{\n\
                         \x20                       Ok(Some(row)) => {}::from_row(&row),\n\
                         \x20                       _ => return Ok(Response::builder().status(StatusCode::NOT_FOUND).body(Full::new(Bytes::new())).unwrap()),\n\
                         \x20                   }},\n\
                         \x20                   Err(_) => return Ok(Response::builder().status(StatusCode::SERVICE_UNAVAILABLE).body(Full::new(Bytes::new())).unwrap()),\n\
                         \x20               }},\n\
                         \x20               Err(_) => return Ok(Response::builder().status(StatusCode::SERVICE_UNAVAILABLE).body(Full::new(Bytes::new())).unwrap()),\n\
                         \x20           }};\n",
                        pn, p._name, pn, pn, pn, tbl, pn, rp
                    ));
                    call_args.push(format!("&mut {}", pn));
                }
                _ => {
                    out.push_str(&format!(
                        "            let __s_{} = get_param(\"{}\");\n            let {} = __s_{}.as_ref();\n",
                        pn, p._name, pn, pn
                    ));
                    call_args.push(pn);
                }
            }
        }
        let asn_sql = to_sql_ident(&act.name);
        out.push_str(&format!(
            "            let res = TRACEPARENT.scope(trace_ctx, JWT_GROUPS.scope(jwt_groups, rt.act_{}({}))).await;\n\
             \x20           let us = t0.elapsed().as_micros() as u64;\n\
             \x20           let st = res.outcome.http_status();\n\
             \x20           rt.metrics.act_{}_us_sum.fetch_add(us, Ordering::Relaxed);\n\
             \x20           if st == StatusCode::OK {{ rt.metrics.act_{}_ok.fetch_add(1, Ordering::Relaxed); }} else {{ rt.metrics.act_{}_err.fetch_add(1, Ordering::Relaxed); }}\n\
             \x20           tracing::info!(trace_id = trace_ctx.trace_id_str(), action = \"{}\", outcome = ?res.outcome, status = st.as_u16(), latency_us = us, \"action_completed\");\n\
             \x20           let end_ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos() as u64).unwrap_or(start_ns);\n\
             \x20           rt.emit_otel_span(trace_ctx, \"{}\", start_ns, end_ns, st.as_u16());\n\
             \x20           let (ct, resp_body) = if wants_json {{ (\"application/json\", format!(\"{{{{\\\"outcome\\\":\\\"{{:?}}\\\"}}}}\", res.outcome)) }} else {{ (\"text/plain\", format!(\"{{:?}}\", res.outcome)) }};\n\
             \x20           Ok(Response::builder().status(st).header(\"content-type\", ct).header(\"traceparent\", trace_ctx.header_str()).body(Full::new(Bytes::from(resp_body))).unwrap())\n\
             \x20       }}\n",
            asn,
            call_args.join(", "),
            asn_sql,
            asn_sql,
            asn_sql,
            act.name,
            act.name
        ));
    }
    out.push_str(
        "        _ => Ok(Response::builder().status(StatusCode::NOT_FOUND).body(Full::new(Bytes::new())).unwrap()),\n\
         \x20   }\n}\n\n",
    );

    // Embedded unit tests
    out.push_str("#[cfg(test)]\nmod tests {\n    use super::*;\n\n    #[test]\n    fn test_compiled_invariants_and_pii() {\n");
    for r in &spec.resources {
        let rp = to_pascal(&r.name);
        out.push_str(&format!("        let item = {}::default();\n", rp));
        for f in &r.fields {
            if f.is_pii {
                out.push_str("        assert!(format!(\"{:?}\", item).contains(\"[REDACTED]\"));\n");
                break;
            }
        }
        out.push_str("        let _ = item;\n");
    }
    for (ci, cg) in spec.groups.iter().enumerate() {
        for (ai, ag) in spec.groups.iter().enumerate() {
            if spec.group_closure[ci][ai] {
                out.push_str(&format!(
                    "        assert!(Group::{}.implies(Group::{}));\n",
                    to_pascal(&cg.name),
                    to_pascal(&ag.name)
                ));
            }
        }
    }
    out.push_str("    }\n\n");
    out.push_str(
        "    #[test]\n\
         \x20   fn test_ring_jwt_ed25519_verification() {\n\
         \x20       use ring::rand::SystemRandom;\n\
         \x20       use ring::signature::{Ed25519KeyPair, KeyPair};\n\
         \x20       fn b64u(data: &[u8]) -> String {\n\
         \x20           const T: &[u8; 64] = b\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_\";\n\
         \x20           let mut out = String::with_capacity((data.len() * 4).div_ceil(3));\n\
         \x20           let mut chunks = data.chunks_exact(3);\n\
         \x20           for c in &mut chunks {\n\
         \x20               out.push(T[(c[0] >> 2) as usize] as char);\n\
         \x20               out.push(T[(((c[0] & 3) << 4) | (c[1] >> 4)) as usize] as char);\n\
         \x20               out.push(T[(((c[1] & 0xf) << 2) | (c[2] >> 6)) as usize] as char);\n\
         \x20               out.push(T[(c[2] & 0x3f) as usize] as char);\n\
         \x20           }\n\
         \x20           let r = chunks.remainder();\n\
         \x20           if r.len() == 1 {\n\
         \x20               out.push(T[(r[0] >> 2) as usize] as char);\n\
         \x20               out.push(T[((r[0] & 3) << 4) as usize] as char);\n\
         \x20           } else if r.len() == 2 {\n\
         \x20               out.push(T[(r[0] >> 2) as usize] as char);\n\
         \x20               out.push(T[(((r[0] & 3) << 4) | (r[1] >> 4)) as usize] as char);\n\
         \x20               out.push(T[((r[1] & 0xf) << 2) as usize] as char);\n\
         \x20           }\n\
         \x20           out\n\
         \x20       }\n\
         \x20       let rng = SystemRandom::new();\n\
         \x20       let pkcs8 = Ed25519KeyPair::generate_pkcs8(&rng).unwrap();\n\
         \x20       let kp = Ed25519KeyPair::from_pkcs8(pkcs8.as_ref()).unwrap();\n\
         \x20       let jwk = JwkKey::Ed25519(kp.public_key().as_ref().to_vec());\n\
         \x20       let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs();\n\
         \x20       let hdr = b64u(br#\"{\"alg\":\"EdDSA\",\"kid\":\"k1\"}\"#);\n\
         \x20       let pay = b64u(format!(r#\"{{\"sub\":\"alice\",\"iss\":\"https://idp.test\",\"aud\":\"api\",\"exp\":{}}}\"#, now + 3600).as_bytes());\n\
         \x20       let msg = format!(\"{}.{}\", hdr, pay);\n\
         \x20       let sig = b64u(kp.sign(msg.as_bytes()).as_ref());\n\
         \x20       let token = format!(\"{}.{}\", msg, sig);\n\
         \x20       let verifier = OidcVerifier::new(OidcConfig {\n\
         \x20           enabled: true,\n\
         \x20           issuer: Some(\"https://idp.test\".to_string()),\n\
         \x20           jwks_uri: None,\n\
         \x20           audiences: vec![\"api\".to_string()],\n\
         \x20           algorithms: vec![JwtAlg::EdDSA],\n\
         \x20           actor_claim: \"sub\".to_string(),\n\
         \x20           groups_claim: \"groups\".to_string(),\n\
         \x20           leeway_secs: 30,\n\
         \x20           refresh_secs: 300,\n\
         \x20           dev_allow_x_actor: false,\n\
         \x20       });\n\
         \x20       let (actor, _) = verifier.verify_jwt_with_key(&token, &jwk).expect(\"valid Ed25519 JWT\");\n\
         \x20       assert_eq!(actor, \"alice\");\n\
         \x20       // Tampered signature must fail\n\
         \x20       let mut bad = token.clone();\n\
         \x20       bad.pop();\n\
         \x20       bad.push(if token.ends_with('A') { 'B' } else { 'A' });\n\
         \x20       assert!(verifier.verify_jwt_with_key(&bad, &jwk).is_err());\n\
         \x20       // Expired token must fail\n\
         \x20       let exp_pay = b64u(format!(r#\"{{\"sub\":\"alice\",\"iss\":\"https://idp.test\",\"aud\":\"api\",\"exp\":{}}}\"#, now.saturating_sub(120)).as_bytes());\n\
         \x20       let exp_msg = format!(\"{}.{}\", hdr, exp_pay);\n\
         \x20       let exp_tok = format!(\"{}.{}\", exp_msg, b64u(kp.sign(exp_msg.as_bytes()).as_ref()));\n\
         \x20       assert!(verifier.verify_jwt_with_key(&exp_tok, &jwk).is_err());\n\
         \x20   }\n\
         }\n",
    );

    out
}

/* ==================== 4. Runnable Binary Entrypoint (src/main.rs) ==================== */

fn gen_main_rs(_spec: &Spec, crate_name: &str) -> String {
    format!(
        "// Compiled cloud-native server binary (Tokio + hyper HTTP/1.1 + deadpool-postgres + lapin + OTel/Prometheus).\n\
         use std::net::SocketAddr;\n\
         use std::sync::atomic::Ordering;\n\
         use std::sync::Arc;\n\
         use std::time::Duration;\n\
         use deadpool_postgres::{{Config, Runtime as DpRuntime}};\n\
         use hyper::server::conn::http1;\n\
         use hyper::service::service_fn;\n\
         use hyper_util::rt::TokioIo;\n\
         use lapin::{{Connection, ConnectionProperties}};\n\
         use tokio::net::TcpListener;\n\
         use tokio_postgres::NoTls;\n\
         use tracing_subscriber::{{fmt, EnvFilter}};\n\
         use {}::{{handle_http, OidcConfig, Runtime, SystemUrls}};\n\n\
         async fn shutdown_signal() {{\n\
         \x20   let ctrl_c = async {{\n\
         \x20       let _ = tokio::signal::ctrl_c().await;\n\
         \x20   }};\n\
         \x20   #[cfg(unix)]\n\
         \x20   let terminate = async {{\n\
         \x20       if let Ok(mut sig) = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()) {{\n\
         \x20           sig.recv().await;\n\
         \x20       }}\n\
         \x20   }};\n\
         \x20   #[cfg(not(unix))]\n\
         \x20   let terminate = std::future::pending::<()>();\n\
         \x20   tokio::select! {{ _ = ctrl_c => {{}}, _ = terminate => {{}} }}\n\
         }}\n\n\
         #[allow(deprecated)]\n\
         #[tokio::main]\n\
         async fn main() -> Result<(), Box<dyn std::error::Error>> {{\n\
         \x20   let _ = rustls::crypto::ring::default_provider().install_default();\n\
         \x20   // Structured JSON technical logging (RUST_LOG=info by default)\n\
         \x20   let filter = EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new(\"info\"));\n\
         \x20   fmt().json().with_env_filter(filter).with_target(false).init();\n\n\
         \x20   let db_url = std::env::var(\"DATABASE_URL\").unwrap_or_else(|_| \"postgres://postgres:postgres@127.0.0.1:5432/postgres\".to_string());\n\
         \x20   let mut pg_cfg = Config::new();\n\
         \x20   pg_cfg.url = Some(db_url.clone());\n\
         \x20   if let Ok(max_sz) = std::env::var(\"PG_MAX_POOL_SIZE\").ok().and_then(|s| s.parse::<usize>().ok()).ok_or(()) {{\n\
         \x20       pg_cfg.pool = Some(deadpool_postgres::PoolConfig::new(max_sz));\n\
         \x20   }}\n\
         \x20   let use_pg_tls = std::env::var(\"PG_TLS\").map(|v| v == \"true\" || v == \"1\").unwrap_or_else(|_| db_url.contains(\"sslmode=require\") || db_url.contains(\"sslmode=verify\"));\n\
         \x20   let pg = if use_pg_tls {{\n\
         \x20       let mut roots = rustls::RootCertStore::empty();\n\
         \x20       roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());\n\
         \x20       let tls_cfg = rustls::ClientConfig::builder().with_root_certificates(roots).with_no_client_auth();\n\
         \x20       let tls = tokio_postgres_rustls::MakeRustlsConnect::new(tls_cfg);\n\
         \x20       pg_cfg.create_pool(Some(DpRuntime::Tokio1), tls)?\n\
         \x20   }} else {{\n\
         \x20       pg_cfg.create_pool(Some(DpRuntime::Tokio1), NoTls)?\n\
         \x20   }};\n\n\
         \x20   let amqp_url = std::env::var(\"RABBITMQ_URL\").unwrap_or_else(|_| \"amqp://guest:guest@127.0.0.1:5672/%2f\".to_string());\n\
         \x20   let amqp_conn = Connection::connect(&amqp_url, ConnectionProperties::default()).await?;\n\
         \x20   let amqp = amqp_conn.create_channel().await?;\n\
         \x20   let exchange = std::env::var(\"RABBITMQ_EXCHANGE\").unwrap_or_else(|_| \"{}\".to_string());\n\n\
         \x20   let oidc_cfg = OidcConfig::from_env();\n\
         \x20   let rt = Arc::new(Runtime::new(pg, amqp, exchange, SystemUrls::from_env(), oidc_cfg));\n\
         \x20   if rt.oidc.cfg.enabled {{\n\
         \x20       match rt.oidc.refresh_jwks(&rt.http).await {{\n\
         \x20           Ok(n) => tracing::info!(keys = n, \"oidc_jwks_loaded\"),\n\
         \x20           Err(e) => tracing::warn!(err = %e, \"oidc_jwks_initial_load_failed\"),\n\
         \x20       }}\n\
         \x20       let jwks_rt = Arc::clone(&rt);\n\
         \x20       let refresh_secs = rt.oidc.cfg.refresh_secs.max(15);\n\
         \x20       tokio::spawn(async move {{\n\
         \x20           while !jwks_rt.draining.load(Ordering::Relaxed) {{\n\
         \x20               tokio::time::sleep(Duration::from_secs(refresh_secs)).await;\n\
         \x20               let _ = jwks_rt.oidc.refresh_jwks(&jwks_rt.http).await;\n\
         \x20           }}\n\
         \x20       }});\n\
         \x20   }}\n\
         \x20   rt.setup_amqp().await?;\n\
         \x20   let prefetch: u16 = std::env::var(\"RABBITMQ_PREFETCH\").ok().and_then(|s| s.parse().ok()).unwrap_or(64);\n\
         \x20   rt.start_event_consumers(&amqp_conn, prefetch).await?;\n\n\
         \x20   // Background SKIP LOCKED outbox relay\n\
         \x20   let relay_rt = Arc::clone(&rt);\n\
         \x20   tokio::spawn(async move {{\n\
         \x20       while !relay_rt.draining.load(Ordering::Relaxed) {{\n\
         \x20           match relay_rt.flush_outbox_batch(100).await {{\n\
         \x20               Ok(0) | Err(_) => tokio::time::sleep(Duration::from_millis(25)).await,\n\
         \x20               Ok(_) => {{}}\n\
         \x20           }}\n\
         \x20       }}\n\
         \x20   }});\n\n\
         \x20   let addr: SocketAddr = std::env::var(\"LISTEN_ADDR\").unwrap_or_else(|_| \"0.0.0.0:8080\".to_string()).parse()?;\n\
         \x20   let listener = TcpListener::bind(addr).await?;\n\
         \x20   tracing::info!(addr = %addr, service = \"{}\", \"server_started\");\n\n\
         \x20   let shutdown = shutdown_signal();\n\
         \x20   tokio::pin!(shutdown);\n\
         \x20   loop {{\n\
         \x20       tokio::select! {{\n\
         \x20           _ = &mut shutdown => {{\n\
         \x20               tracing::info!(\"shutdown_signal_received_draining\");\n\
         \x20               rt.draining.store(true, Ordering::SeqCst);\n\
         \x20               break;\n\
         \x20           }}\n\
         \x20           res = listener.accept() => {{\n\
         \x20               if let Ok((stream, _)) = res {{\n\
         \x20                   let _ = stream.set_nodelay(true);\n\
         \x20                   let io = TokioIo::new(stream);\n\
         \x20                   let rt_clone = Arc::clone(&rt);\n\
         \x20                   tokio::spawn(async move {{\n\
         \x20                       let _ = http1::Builder::new()\n\
         \x20                           .keep_alive(true)\n\
         \x20                           .serve_connection(io, service_fn(move |req| handle_http(Arc::clone(&rt_clone), req)))\n\
         \x20                           .await;\n\
         \x20                   }});\n\
         \x20               }}\n\
         \x20           }}\n\
         \x20       }}\n\
         \x20   }}\n\n\
         \x20   // Drain in-flight requests up to SHUTDOWN_GRACE_SECS\n\
         \x20   let grace_secs: u64 = std::env::var(\"SHUTDOWN_GRACE_SECS\").ok().and_then(|s| s.parse().ok()).unwrap_or(15);\n\
         \x20   let deadline = tokio::time::Instant::now() + Duration::from_secs(grace_secs);\n\
         \x20   while (rt.metrics.http_inflight.load(Ordering::Relaxed) + rt.metrics.events_inflight.load(Ordering::Relaxed)) > 0 && tokio::time::Instant::now() < deadline {{\n\
         \x20       tokio::time::sleep(Duration::from_millis(50)).await;\n\
         \x20   }}\n\
         \x20   tracing::info!(remaining_http = rt.metrics.http_inflight.load(Ordering::Relaxed), remaining_events = rt.metrics.events_inflight.load(Ordering::Relaxed), \"server_stopped\");\n\
         \x20   Ok(())\n\
         }}\n",
        crate_name, crate_name, crate_name
    )
}

/* ==================== 5. OpenAPI 3.1, docker-compose, Dockerfile & Kubernetes ==================== */

fn gen_openapi_json(spec: &Spec, crate_name: &str) -> String {
    let mut paths = serde_json::Map::new();
    for act in &spec.actions {
        let asn = to_snake(&act.name);
        let method = act
            .http_method
            .as_deref()
            .unwrap_or("POST")
            .to_ascii_lowercase();
        let path = act
            .http_path
            .clone()
            .unwrap_or_else(|| format!("/actions/{}", asn));

        let mut props = serde_json::Map::new();
        for p in &act.params {
            let jty = match p.ty {
                ValueType::Int => "integer",
                ValueType::Bool => "boolean",
                _ => "string",
            };
            props.insert(p._name.clone(), serde_json::json!({ "type": jty }));
        }

        let mut responses = serde_json::Map::new();
        responses.insert(
            "200".to_string(),
            serde_json::json!({ "description": "Ok" }),
        );
        for br in &act.branches {
            let (code, desc) = match &br.category {
                ErrorCategory::Unauthorized => ("403", "Unauthorized"),
                ErrorCategory::NotFound => ("404", "NotFound"),
                ErrorCategory::ConcurrencyConflict => ("409", "ConcurrencyConflict"),
                ErrorCategory::DuplicateRequest => ("409", "DuplicateRequest"),
                ErrorCategory::InvalidState | ErrorCategory::RuleViolation => ("422", "RuleViolation"),
                ErrorCategory::Fault(f) => ("422", f.as_str()),
                ErrorCategory::Timeout => ("504", "Timeout"),
                ErrorCategory::ResourceUnavailable => ("503", "ResourceUnavailable"),
                ErrorCategory::Ok => continue,
            };
            responses
                .entry(code.to_string())
                .or_insert_with(|| serde_json::json!({ "description": desc }));
        }

        let mut op = serde_json::json!({
            "operationId": act.name,
            "responses": responses,
        });
        if !props.is_empty() && method != "get" && method != "delete" {
            op["requestBody"] = serde_json::json!({
                "required": true,
                "content": {
                    "application/json": {
                        "schema": { "type": "object", "properties": props }
                    }
                }
            });
        }

        let entry = paths
            .entry(path)
            .or_insert_with(|| serde_json::Value::Object(serde_json::Map::new()));
        if let Some(m) = entry.as_object_mut() {
            m.insert(method, op);
        }
    }

    let doc = serde_json::json!({
        "openapi": "3.1.0",
        "info": {
            "title": crate_name,
            "version": "1.0.0"
        },
        "paths": paths
    });
    serde_json::to_string_pretty(&doc).unwrap_or_else(|_| "{}".to_string())
}

fn gen_docker_compose_yml(_spec: &Spec, crate_name: &str) -> String {
    format!(
        "services:\n\
         \x20 postgres:\n\
         \x20   image: postgres:16-alpine\n\
         \x20   environment:\n\
         \x20     POSTGRES_USER: postgres\n\
         \x20     POSTGRES_PASSWORD: postgres\n\
         \x20     POSTGRES_DB: {crate_name}\n\
         \x20   ports:\n\
         \x20     - \"5432:5432\"\n\
         \x20   volumes:\n\
         \x20     - ./schema.sql:/docker-entrypoint-initdb.d/01_schema.sql:ro\n\
         \x20   healthcheck:\n\
         \x20     test: [\"CMD-SHELL\", \"pg_isready -U postgres\"]\n\
         \x20     interval: 2s\n\
         \x20     timeout: 2s\n\
         \x20     retries: 15\n\n\
         \x20 rabbitmq:\n\
         \x20   image: rabbitmq:4-management-alpine\n\
         \x20   ports:\n\
         \x20     - \"5672:5672\"\n\
         \x20     - \"15672:15672\"\n\
         \x20   healthcheck:\n\
         \x20     test: [\"CMD\", \"rabbitmq-diagnostics\", \"-q\", \"ping\"]\n\
         \x20     interval: 3s\n\
         \x20     timeout: 3s\n\
         \x20     retries: 15\n\n\
         \x20 {crate_name}:\n\
         \x20   build: .\n\
         \x20   ports:\n\
         \x20     - \"8080:8080\"\n\
         \x20   environment:\n\
         \x20     LISTEN_ADDR: 0.0.0.0:8080\n\
         \x20     RUST_LOG: info\n\
         \x20     DATABASE_URL: postgres://postgres:postgres@postgres:5432/{crate_name}\n\
         \x20     RABBITMQ_URL: amqp://guest:guest@rabbitmq:5672/%2f\n\
         \x20     OIDC_DEV_ALLOW_X_ACTOR: \"true\"\n\
         \x20   depends_on:\n\
         \x20     postgres:\n\
         \x20       condition: service_healthy\n\
         \x20     rabbitmq:\n\
         \x20       condition: service_healthy\n"
    )
}

fn gen_dockerfile(crate_name: &str) -> String {
    format!(
        "# syntax=docker/dockerfile:1.7\n\
         # Multi-stage tuned production image (LTO native binary + distroless nonroot ~20MB)\n\
         FROM rust:1-slim-bookworm AS builder\n\
         WORKDIR /src\n\
         RUN apt-get update && apt-get install -y --no-install-recommends pkg-config ca-certificates lld clang && rm -rf /var/lib/apt/lists/*\n\
         \n\
         # Dependency cache layer\n\
         COPY Cargo.toml ./\n\
         COPY .cargo ./.cargo\n\
         RUN mkdir -p src && echo 'fn main() {{}}' > src/main.rs && echo '' > src/lib.rs && cargo build --release && rm -rf src\n\
         \n\
         # Compile verified bspec service with fat LTO\n\
         COPY src ./src\n\
         RUN cargo build --release --locked 2>/dev/null || cargo build --release\n\
         \n\
         FROM gcr.io/distroless/cc-debian12:nonroot\n\
         WORKDIR /app\n\
         COPY --from=builder /src/target/release/{} /app/service\n\
         COPY schema.sql /app/schema.sql\n\
         USER 65532:65532\n\
         EXPOSE 8080\n\
         ENV LISTEN_ADDR=0.0.0.0:8080 RUST_LOG=info SHUTDOWN_GRACE_SECS=15\n\
         ENTRYPOINT [\"/app/service\"]\n",
        crate_name
    )
}

fn gen_k8s_yaml(spec: &Spec, crate_name: &str) -> String {
    let mut env_lines = String::from(
        "            - name: LISTEN_ADDR\n              value: \"0.0.0.0:8080\"\n\
         \x20           - name: RUST_LOG\n              value: \"info\"\n\
         \x20           - name: SHUTDOWN_GRACE_SECS\n              value: \"15\"\n\
         \x20           - name: DATABASE_URL\n              valueFrom:\n                secretKeyRef:\n                  name: bspec-secrets\n                  key: database-url\n\
         \x20           - name: RABBITMQ_URL\n              valueFrom:\n                secretKeyRef:\n                  name: bspec-secrets\n                  key: rabbitmq-url\n\
         \x20           - name: OTEL_EXPORTER_OTLP_ENDPOINT\n              value: \"http://otel-collector.observability.svc.cluster.local:4318\"\n\
         \x20           - name: RABBITMQ_PREFETCH\n              value: \"64\"\n\
         \x20           - name: OIDC_ISSUER\n              value: \"\"\n\
         \x20           - name: OIDC_AUDIENCE\n              value: \"\"\n\
         \x20           - name: OIDC_ACTOR_CLAIM\n              value: \"sub\"\n\
         \x20           - name: OIDC_GROUPS_CLAIM\n              value: \"groups\"\n",
    );
    for s in &spec.systems {
        env_lines.push_str(&format!(
            "            - name: {}_URL\n              value: \"http://{}:8080\"\n",
            to_screaming(&s.name),
            to_sql_ident(&s.name).replace('_', "-")
        ));
    }
    let app = crate_name.replace('_', "-");
    format!(
        "apiVersion: apps/v1\n\
         kind: Deployment\n\
         metadata:\n\
         \x20 name: {app}\n\
         \x20 labels:\n\
         \x20   app.kubernetes.io/name: {app}\n\
         spec:\n\
         \x20 replicas: 2\n\
         \x20 selector:\n\
         \x20   matchLabels:\n\
         \x20     app.kubernetes.io/name: {app}\n\
         \x20 template:\n\
         \x20   metadata:\n\
         \x20     labels:\n\
         \x20       app.kubernetes.io/name: {app}\n\
         \x20     annotations:\n\
         \x20       prometheus.io/scrape: \"true\"\n\
         \x20       prometheus.io/port: \"8080\"\n\
         \x20       prometheus.io/path: \"/metrics\"\n\
         \x20   spec:\n\
         \x20     terminationGracePeriodSeconds: 30\n\
         \x20     securityContext:\n\
         \x20       runAsNonRoot: true\n\
         \x20       runAsUser: 65532\n\
         \x20       fsGroup: 65532\n\
         \x20       seccompProfile:\n\
         \x20         type: RuntimeDefault\n\
         \x20     containers:\n\
         \x20       - name: {app}\n\
         \x20         image: {app}:latest\n\
         \x20         ports:\n\
         \x20           - name: http\n\
         \x20             containerPort: 8080\n\
         \x20         env:\n\
         {env_lines}\
         \x20         resources:\n\
         \x20           requests:\n\
         \x20             cpu: 100m\n\
         \x20             memory: 64Mi\n\
         \x20           limits:\n\
         \x20             cpu: 1000m\n\
         \x20             memory: 256Mi\n\
         \x20         securityContext:\n\
         \x20           allowPrivilegeEscalation: false\n\
         \x20           readOnlyRootFilesystem: true\n\
         \x20           capabilities:\n\
         \x20             drop: [\"ALL\"]\n\
         \x20         startupProbe:\n\
         \x20           httpGet:\n\
         \x20             path: /healthz\n\
         \x20             port: http\n\
         \x20           failureThreshold: 15\n\
         \x20           periodSeconds: 2\n\
         \x20         readinessProbe:\n\
         \x20           httpGet:\n\
         \x20             path: /readyz\n\
         \x20             port: http\n\
         \x20           periodSeconds: 5\n\
         \x20           timeoutSeconds: 2\n\
         \x20         livenessProbe:\n\
         \x20           httpGet:\n\
         \x20             path: /healthz\n\
         \x20             port: http\n\
         \x20           periodSeconds: 10\n\
         \x20           timeoutSeconds: 2\n\
         \x20         lifecycle:\n\
         \x20           preStop:\n\
         \x20             sleep:\n\
         \x20               seconds: 5\n\
         ---\n\
         apiVersion: v1\n\
         kind: Service\n\
         metadata:\n\
         \x20 name: {app}\n\
         spec:\n\
         \x20 selector:\n\
         \x20   app.kubernetes.io/name: {app}\n\
         \x20 ports:\n\
         \x20   - name: http\n\
         \x20     port: 80\n\
         \x20     targetPort: http\n\
         ---\n\
         apiVersion: policy/v1\n\
         kind: PodDisruptionBudget\n\
         metadata:\n\
         \x20 name: {app}-pdb\n\
         spec:\n\
         \x20 minAvailable: 1\n\
         \x20 selector:\n\
         \x20   matchLabels:\n\
         \x20     app.kubernetes.io/name: {app}\n"
    )
}

/* ==================== 5. Fused Statement & SQL Emitters ==================== */

#[allow(clippy::too_many_arguments)]
fn emit_fused_stmts(
    spec: &Spec,
    ap: &str,
    ret_ty: Option<&ValueType>,
    branches: &[Branch],
    stmts: &[Stmt],
    var_types: &mut Vec<(String, String, ValueType, bool)>,
    in_tx: bool,
    in_comp: bool,
    ind: &str,
    out: &mut String,
) {
    let ret_none = if ret_ty.is_some() { ", value: None" } else { "" };
    let has_cc = branches
        .iter()
        .any(|b| b.category == ErrorCategory::ConcurrencyConflict);
    let has_rv = branches
        .iter()
        .any(|b| b.category == ErrorCategory::RuleViolation);

    let mut idx = 0;
    while idx < stmts.len() {
        if !in_tx && !in_comp {
            let batch_len = parallel_call_batch_len(spec, stmts, idx);
            if batch_len >= 2 {
                emit_fused_parallel_batch(
                    spec,
                    ap,
                    ret_ty,
                    branches,
                    &stmts[idx..idx + batch_len],
                    var_types,
                    ind,
                    out,
                );
                idx += batch_len;
                continue;
            }
        }

        let st = &stmts[idx];
        idx += 1;

        match &st.kind {
            StmtKind::Assume { cond } => {
                let c = emit_rust_expr(cond, var_types, spec);
                if in_tx {
                    out.push_str(&format!("{}if !({}) {{ return Err(TxFail::Rule); }}\n", ind, c));
                } else {
                    let oc = if has_rv {
                        format!("{}Outcome::RuleViolation", ap)
                    } else {
                        format!("{}Outcome::ResourceUnavailable", ap)
                    };
                    out.push_str(&format!(
                        "{}if !({}) {{ return {}Result {{ outcome: {}{} }}; }}\n",
                        ind, c, ap, oc, ret_none
                    ));
                }
            }
            StmtKind::Return { value } => {
                let v = emit_rust_expr(value, var_types, spec);
                if let Some(rt) = ret_ty {
                    let v_owned = if matches!(rt, ValueType::Key | ValueType::Actor) {
                        format!("{}.to_string()", v)
                    } else if matches!(rt, ValueType::Resource { .. }) {
                        format!("{}.clone()", v)
                    } else {
                        v
                    };
                    out.push_str(&format!(
                        "{}return {}Result {{ outcome: {}Outcome::Ok, value: Some({}) }};\n",
                        ind, ap, ap, v_owned
                    ));
                } else {
                    out.push_str(&format!(
                        "{}return {}Result {{ outcome: {}Outcome::Ok }};\n",
                        ind, ap, ap
                    ));
                }
            }
            StmtKind::LetCall {
                var_name,
                callee,
                args,
                retries,
                best_effort,
                ..
            } => {
                let cp = to_pascal(callee);
                let csn = to_snake(callee);
                let rvar = to_snake(var_name);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let c_ret = callee_act
                    .and_then(|a| a.return_type.clone())
                    .unwrap_or(ValueType::Int);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                let call_args = build_fused_call_args(callee_act, args, var_types, spec, false);

                out.push_str(&format!(
                    "{}let mut {} = {};\n{}for __att in 0..={} {{\n{}    let __cr = self.http_call_{}({}).await;\n{}    if __cr.outcome == {}Outcome::Ok {{ if let Some(v) = __cr.value {{ {} = v; }} break; }}\n",
                    ind, rvar, rust_zero_expr(&c_ret, true), ind, retries, ind, csn, call_args, ind, cp, rvar
                ));
                if !is_be {
                    out.push_str(&format!("{}    if __att == {} {{\n", ind, retries));
                    if in_tx {
                        out.push_str(&format!("{}        return Err(TxFail::Db);\n", ind));
                    } else {
                        emit_fused_failure_dispatch(
                            spec,
                            ap,
                            &cp,
                            callee_act,
                            ret_ty,
                            branches,
                            var_types,
                            in_comp,
                            "__cr",
                            &format!("{}        ", ind),
                            out,
                        );
                    }
                    out.push_str(&format!("{}    }}\n", ind));
                }
                out.push_str(&format!("{}}}\n", ind));
                var_types.push((var_name.clone(), rvar, c_ret, false));
            }
            StmtKind::Call {
                callee,
                args,
                retries,
                best_effort,
                ..
            } => {
                let cp = to_pascal(callee);
                let csn = to_snake(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                let call_args = build_fused_call_args(callee_act, args, var_types, spec, false);

                out.push_str(&format!(
                    "{}for __att in 0..={} {{\n{}    let __cr = self.http_call_{}({}).await;\n{}    if __cr.outcome == {}Outcome::Ok {{ break; }}\n",
                    ind, retries, ind, csn, call_args, ind, cp
                ));
                if !is_be {
                    out.push_str(&format!("{}    if __att == {} {{\n", ind, retries));
                    if in_tx {
                        out.push_str(&format!("{}        return Err(TxFail::Db);\n", ind));
                    } else {
                        emit_fused_failure_dispatch(
                            spec,
                            ap,
                            &cp,
                            callee_act,
                            ret_ty,
                            branches,
                            var_types,
                            in_comp,
                            "__cr",
                            &format!("{}        ", ind),
                            out,
                        );
                    }
                    out.push_str(&format!("{}    }}\n", ind));
                }
                out.push_str(&format!("{}}}\n", ind));
            }
            StmtKind::Spawn { event_name, args, .. } => {
                let payload = if args.is_empty() {
                    "String::new()".to_string()
                } else {
                    let arg_exprs: Vec<String> = args
                        .iter()
                        .map(|a| {
                            let is_res = matches!(a.ty, ValueType::Resource { .. })
                                || matches!(&a.kind, ExprKind::Ident { name, .. } if var_types
                                    .iter()
                                    .rev()
                                    .find(|(n, _, _, _)| n == name)
                                    .is_some_and(|(_, _, ty, _)| matches!(ty, ValueType::Resource { .. })));
                            if is_res {
                                format!("{}.id", emit_rust_expr(a, var_types, spec))
                            } else {
                                emit_rust_expr(a, var_types, spec)
                            }
                        })
                        .collect();
                    let fmt_pat = vec!["{}"; arg_exprs.len()].join("|");
                    format!("format!(\"{}\", {})", fmt_pat, arg_exprs.join(", "))
                };
                if in_tx {
                    out.push_str(&format!(
                        "{}{{\n{}    let __p = {};\n{}    let __s = __tx.prepare_cached(\"INSERT INTO outbox_events (event_name, payload_json) VALUES ($1, to_jsonb($2::text))\").await.map_err(|_| TxFail::Db)?;\n{}    __tx.execute(&__s, &[&\"{}\", &__p]).await.map_err(|_| TxFail::Db)?;\n{}}}\n",
                        ind, ind, payload, ind, ind, event_name, ind
                    ));
                } else {
                    out.push_str(&format!(
                        "{}if self.publish_amqp(\"{}\", {}.as_bytes()).await.is_err() {{ return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }}; }}\n",
                        ind, event_name, payload, ap, ap, ret_none
                    ));
                }
            }
            StmtKind::Assign {
                target_name,
                field_name,
                value,
            } => {
                let rvar = var_types
                    .iter()
                    .rev()
                    .find(|(n, _, _, _)| n == target_name)
                    .map(|(_, g, _, _)| g.clone())
                    .unwrap_or_else(|| to_snake(target_name));
                let val_rs = emit_rust_expr(value, var_types, spec);
                let field_sn = to_snake(field_name);
                let mut emitted_assign = false;
                if let Some((_, _, ValueType::Resource { name: rname, .. }, _)) =
                    var_types.iter().rev().find(|(n, _, _, _)| n == target_name)
                {
                    if let Some(fd) = spec
                        .resources
                        .iter()
                        .find(|r| r.name == *rname)
                        .and_then(|r| r.fields.iter().find(|f| &f.name == field_name))
                    {
                        match &fd.ty {
                            ValueType::Key | ValueType::Actor => {
                                // Buffer-reusing in-place update (zero heap alloc for <=24B or reused capacity)
                                out.push_str(&format!(
                                    "{}{}.{}.clear();\n{}{}.{}.push_str({});\n",
                                    ind, rvar, field_sn, ind, rvar, field_sn, val_rs
                                ));
                                emitted_assign = true;
                            }
                            ValueType::Resource { .. } => {
                                let is_res = matches!(value.ty, ValueType::Resource { .. })
                                    || matches!(&value.kind, ExprKind::Ident { name, .. } if var_types
                                        .iter()
                                        .rev()
                                        .find(|(n, _, _, _)| n == name)
                                        .is_some_and(|(_, _, ty, _)| matches!(ty, ValueType::Resource { .. })));
                                if is_res {
                                    out.push_str(&format!(
                                        "{}{}.{}.clone_from(&{}.id);\n",
                                        ind, rvar, field_sn, val_rs
                                    ));
                                } else {
                                    out.push_str(&format!(
                                        "{}{}.{}.clear();\n{}{}.{}.push_str({});\n",
                                        ind, rvar, field_sn, ind, rvar, field_sn, val_rs
                                    ));
                                }
                                emitted_assign = true;
                            }
                            _ => {}
                        }
                    }
                }
                if !emitted_assign {
                    out.push_str(&format!("{}{}.{} = {};\n", ind, rvar, field_sn, val_rs));
                }
                if in_tx {
                    if let Some((_, _, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == target_name)
                    {
                        if let Some(res) = spec.resources.iter().find(|r| r.name == *rname) {
                            emit_inline_pg_save(res, &rvar, ind, out);
                        }
                    }
                }
            }
            StmtKind::Create {
                var_name,
                res_name,
                fields,
            }
            | StmtKind::Upsert {
                var_name,
                res_name,
                fields,
            } => {
                let is_upsert = matches!(st.kind, StmtKind::Upsert { .. });
                let rp = to_pascal(res_name);
                let mut f_inits = Vec::new();
                if let Some(res) = spec.resources.iter().find(|r| r.name == *res_name) {
                    if let Some(ref init_st) = res.initial_state {
                        if !fields.iter().any(|(k, _)| k == "state") {
                            f_inits.push(format!("state: {}State::{}", rp, to_pascal(init_st)));
                        }
                    }
                }
                for (fname, fexpr) in fields {
                    let mut v = emit_rust_expr(fexpr, var_types, spec);
                    if let Some(res) = spec.resources.iter().find(|r| r.name == *res_name) {
                        if let Some(fd) = res.fields.iter().find(|f| &f.name == fname) {
                            match &fd.ty {
                                ValueType::Resource { .. } => {
                                    let is_res = matches!(fexpr.ty, ValueType::Resource { .. })
                                        || matches!(&fexpr.kind, ExprKind::Ident { name, .. } if var_types
                                            .iter()
                                            .rev()
                                            .find(|(n, _, _, _)| n == name)
                                            .is_some_and(|(_, _, ty, _)| matches!(ty, ValueType::Resource { .. })));
                                    if is_res {
                                        v = format!("{}.id.clone()", v);
                                    } else {
                                        v = format!("CompactString::new({})", v);
                                    }
                                }
                                ValueType::Key | ValueType::Actor => v = format!("CompactString::new({})", v),
                                _ => {}
                            }
                        }
                    }
                    f_inits.push(format!("{}: {}", to_snake(fname), v));
                }
                let lit = format!("{} {{ {}, ..Default::default() }}", rp, f_inits.join(", "));
                let tmp_var = var_name
                    .as_ref()
                    .map(|v| to_snake(v))
                    .unwrap_or_else(|| "__item".to_string());
                out.push_str(&format!("{}let mut {} = {};\n", ind, tmp_var, lit));
                out.push_str(&format!(
                    "{}if {}.id.is_empty() {{ {}.id = format_compact!(\"{}-{{}}-{{}}\", SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0), TRACE_SEQ.fetch_add(1, Ordering::Relaxed)); }}\n",
                    ind, tmp_var, tmp_var, to_sql_ident(res_name)
                ));
                if in_tx {
                    if let Some(res) = spec.resources.iter().find(|r| r.name == *res_name) {
                        emit_inline_pg_insert(res, &tmp_var, is_upsert, ind, out);
                    }
                }
                if let Some(v) = var_name {
                    let ridx = spec.resources.iter().position(|r| r.name == *res_name);
                    var_types.push((
                        v.clone(),
                        tmp_var,
                        ValueType::Resource {
                            name: res_name.clone(),
                            res_idx: ridx,
                        },
                        false,
                    ));
                }
            }
            StmtKind::Delete { target_name, by_key } => {
                if in_tx {
                    if let Some(kexpr) = by_key {
                        let k = emit_rust_expr(kexpr, var_types, spec);
                        let tbl = to_sql_quoted(target_name);
                        out.push_str(&format!(
                            "{}{{\n{}    let __s = __tx.prepare_cached(\"DELETE FROM {} WHERE id = $1\").await.map_err(|_| TxFail::Db)?;\n{}    __tx.execute(&__s, &[&{}]).await.map_err(|_| TxFail::Db)?;\n{}}}\n",
                            ind, ind, tbl, ind, k, ind
                        ));
                    } else if let Some((_, rvar, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == target_name)
                    {
                        let tbl = to_sql_quoted(rname);
                        out.push_str(&format!(
                            "{}{{\n{}    let __s = __tx.prepare_cached(\"DELETE FROM {} WHERE id = $1\").await.map_err(|_| TxFail::Db)?;\n{}    let __id = {}.id.as_str();\n{}    __tx.execute(&__s, &[&__id]).await.map_err(|_| TxFail::Db)?;\n{}}}\n",
                            ind, ind, tbl, ind, rvar, ind, ind
                        ));
                    }
                }
            }
            StmtKind::Query {
                var_name,
                res_name,
                filter_cols,
                filter_values,
            } => {
                if let Some(v) = var_name {
                    let rvar = to_snake(v);
                    if in_tx {
                        emit_inline_pg_query(
                            spec,
                            res_name,
                            filter_cols,
                            filter_values,
                            var_types,
                            &format!("__rows_{}", rvar),
                            ind,
                            out,
                        );
                        out.push_str(&format!(
                            "{}let mut {} = __rows_{}.into_iter().next().unwrap_or_default();\n",
                            ind, rvar, rvar
                        ));
                    } else {
                        out.push_str(&format!(
                            "{}let mut {} = {}::default();\n",
                            ind,
                            rvar,
                            to_pascal(res_name)
                        ));
                    }
                    let ridx = spec.resources.iter().position(|r| r.name == *res_name);
                    var_types.push((
                        v.clone(),
                        rvar,
                        ValueType::Resource {
                            name: res_name.clone(),
                            res_idx: ridx,
                        },
                        false,
                    ));
                }
            }
            StmtKind::ForQuery {
                var_name,
                res_name,
                filter_cols,
                filter_values,
                body,
            } => {
                let rvar = to_snake(var_name);
                if in_tx {
                    emit_inline_pg_query(
                        spec,
                        res_name,
                        filter_cols,
                        filter_values,
                        var_types,
                        &format!("__rows_{}", rvar),
                        ind,
                        out,
                    );
                    out.push_str(&format!("{}for mut {} in __rows_{} {{\n", ind, rvar, rvar));
                } else {
                    out.push_str(&format!(
                        "{}for mut {} in Vec::<{}>::new() {{\n",
                        ind,
                        rvar,
                        to_pascal(res_name)
                    ));
                }
                let saved = var_types.len();
                let ridx = spec.resources.iter().position(|r| r.name == *res_name);
                var_types.push((
                    var_name.clone(),
                    rvar,
                    ValueType::Resource {
                        name: res_name.clone(),
                        res_idx: ridx,
                    },
                    false,
                ));
                let inner_ind = format!("{}    ", ind);
                emit_fused_stmts(
                    spec, ap, ret_ty, branches, body, var_types, in_tx, in_comp, &inner_ind, out,
                );
                var_types.truncate(saved);
                out.push_str(&format!("{}}}\n", ind));
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let c = emit_rust_expr(cond, var_types, spec);
                out.push_str(&format!("{}if {} {{\n", ind, c));
                let inner_ind = format!("{}    ", ind);
                let saved = var_types.len();
                emit_fused_stmts(
                    spec, ap, ret_ty, branches, then_body, var_types, in_tx, in_comp, &inner_ind,
                    out,
                );
                var_types.truncate(saved);
                if else_body.is_empty() {
                    out.push_str(&format!("{}}}\n", ind));
                } else {
                    out.push_str(&format!("{}}} else {{\n", ind));
                    let saved2 = var_types.len();
                    emit_fused_stmts(
                        spec, ap, ret_ty, branches, else_body, var_types, in_tx, in_comp,
                        &inner_ind, out,
                    );
                    var_types.truncate(saved2);
                    out.push_str(&format!("{}}}\n", ind));
                }
            }
            StmtKind::Tx { locks, body, .. } => {
                out.push_str(&format!(
                    "{}let __txr: Result<(), TxFail> = async {{\n\
                     {}    let __tx = self.pg.get().await.map_err(|_| TxFail::Db)?;\n\
                     {}    __tx.batch_execute(\"BEGIN\").await.map_err(|_| TxFail::Db)?;\n\
                     {}    let __br: Result<(), TxFail> = async {{\n",
                    ind, ind, ind, ind
                ));
                let inner_ind = format!("{}        ", ind);
                for l in locks {
                    if let Some((_, rvar, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == l)
                    {
                        let tbl = to_sql_quoted(rname);
                        out.push_str(&format!(
                            "{}{{\n{}    let __ls = __tx.prepare_cached(\"SELECT 1 FROM {} WHERE id = $1 FOR UPDATE\").await.map_err(|_| TxFail::Db)?;\n{}    let __lid = {}.id.as_str();\n{}    __tx.query_opt(&__ls, &[&__lid]).await.map_err(|_| TxFail::Db)?;\n{}}}\n",
                            inner_ind, inner_ind, tbl, inner_ind, rvar, inner_ind, inner_ind
                        ));
                    } else if spec.resources.iter().any(|r| &r.name == l) {
                        let tbl = to_sql_quoted(l);
                        out.push_str(&format!(
                            "{}__tx.batch_execute(\"LOCK TABLE {} IN SHARE ROW EXCLUSIVE MODE\").await.map_err(|_| TxFail::Db)?;\n",
                            inner_ind, tbl
                        ));
                    }
                }
                let saved = var_types.len();
                emit_fused_stmts(
                    spec, ap, ret_ty, branches, body, var_types, true, in_comp, &inner_ind, out,
                );
                var_types.truncate(saved);
                out.push_str(&format!(
                    "{}Ok(())\n\
                     {}    }}.await;\n\
                     {}    match __br {{\n\
                     {}        Ok(()) => __tx.batch_execute(\"COMMIT\").await.map_err(|_| TxFail::Db),\n\
                     {}        Err(e) => {{ let _ = __tx.batch_execute(\"ROLLBACK\").await; Err(e) }}\n\
                     {}    }}\n\
                     {}}}.await;\n\
                     {}if let Err(__e) = __txr {{\n\
                     {}    match __e {{\n",
                    inner_ind, ind, ind, ind, ind, ind, ind, ind, ind
                ));
                if has_cc {
                    out.push_str(&format!(
                        "{}        TxFail::Conflict => return {}Result {{ outcome: {}Outcome::ConcurrencyConflict{} }},\n",
                        ind, ap, ap, ret_none
                    ));
                }
                if has_rv {
                    out.push_str(&format!(
                        "{}        TxFail::Rule => return {}Result {{ outcome: {}Outcome::RuleViolation{} }},\n",
                        ind, ap, ap, ret_none
                    ));
                }
                out.push_str(&format!(
                    "{}        _ => return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }},\n\
                     {}    }}\n{}}}\n",
                    ind, ap, ap, ret_none, ind, ind
                ));
            }
        }
    }
}

fn emit_inline_pg_save(r: &ResourceDecl, rvar: &str, ind: &str, out: &mut String) {
    let tbl = to_sql_quoted(&r.name);
    let mut set_clauses = Vec::new();
    let mut binds = Vec::new();
    let mut idx = 1usize;
    out.push_str(&format!("{}{{\n", ind));
    if !r.states.is_empty() {
        out.push_str(&format!("{}    let __st = {}.state.as_str();\n", ind, rvar));
        set_clauses.push(format!("state = ${}", idx));
        binds.push("&__st as &(dyn ToSql + Sync)".to_string());
        idx += 1;
    }
    for (fi, f) in r.fields.iter().enumerate() {
        set_clauses.push(format!("{} = ${}", to_sql_ident(&f.name), idx));
        if is_compact_str_field(&f.ty) {
            out.push_str(&format!("{}    let __f_{} = {}.{}.as_str();\n", ind, fi, rvar, to_snake(&f.name)));
            binds.push(format!("&__f_{} as &(dyn ToSql + Sync)", fi));
        } else {
            binds.push(format!("&{}.{} as &(dyn ToSql + Sync)", rvar, to_snake(&f.name)));
        }
        idx += 1;
    }
    set_clauses.push("version = version + 1".to_string());
    let id_p = idx;
    let ver_p = idx + 1;
    out.push_str(&format!("{}    let __id = {}.id.as_str();\n", ind, rvar));
    binds.push("&__id as &(dyn ToSql + Sync)".to_string());
    binds.push(format!("&{}.version as &(dyn ToSql + Sync)", rvar));
    out.push_str(&format!(
        "{}    let __s = __tx.prepare_cached(\"UPDATE {} SET {} WHERE id = ${} AND version = ${}\").await.map_err(|_| TxFail::Db)?;\n\
         {}    if __tx.execute(&__s, &[{}]).await.map_err(|_| TxFail::Db)? == 0 {{ return Err(TxFail::Conflict); }}\n\
         {}    {}.version += 1;\n\
         {}}}\n",
        ind,
        tbl,
        set_clauses.join(", "),
        id_p,
        ver_p,
        ind,
        binds.join(", "),
        ind,
        rvar,
        ind
    ));
}

fn emit_inline_pg_insert(
    r: &ResourceDecl,
    rvar: &str,
    is_upsert: bool,
    ind: &str,
    out: &mut String,
) {
    let tbl = to_sql_quoted(&r.name);
    let rp = to_pascal(&r.name);
    let mut cols = vec!["id".to_string()];
    let mut vals = vec!["$1".to_string()];
    let mut binds = vec!["&__id as &(dyn ToSql + Sync)".to_string()];
    let mut idx = 2usize;
    out.push_str(&format!("{}{{\n{}    let __id = {}.id.as_str();\n", ind, ind, rvar));
    if !r.states.is_empty() {
        out.push_str(&format!("{}    let __st = {}.state.as_str();\n", ind, rvar));
        cols.push("state".to_string());
        vals.push(format!("${}", idx));
        binds.push("&__st as &(dyn ToSql + Sync)".to_string());
        idx += 1;
    }
    for (fi, f) in r.fields.iter().enumerate() {
        cols.push(to_sql_ident(&f.name));
        vals.push(format!("${}", idx));
        if is_compact_str_field(&f.ty) {
            out.push_str(&format!("{}    let __f_{} = {}.{}.as_str();\n", ind, fi, rvar, to_snake(&f.name)));
            binds.push(format!("&__f_{} as &(dyn ToSql + Sync)", fi));
        } else {
            binds.push(format!("&{}.{} as &(dyn ToSql + Sync)", rvar, to_snake(&f.name)));
        }
        idx += 1;
    }
    let sql = if is_upsert {
        let conflict = r
            .indexes
            .iter()
            .find(|ix| ix.is_unique)
            .map(|ix| ix.columns.iter().map(|c| to_sql_ident(c)).collect::<Vec<_>>().join(", "))
            .unwrap_or_else(|| "id".to_string());
        let mut excl = Vec::new();
        if !r.states.is_empty() {
            excl.push("state = EXCLUDED.state".to_string());
        }
        for f in &r.fields {
            let c = to_sql_ident(&f.name);
            excl.push(format!("{} = EXCLUDED.{}", c, c));
        }
        excl.push(format!("version = {}.version + 1", tbl));
        format!(
            "INSERT INTO {} ({}) VALUES ({}) ON CONFLICT ({}) DO UPDATE SET {} RETURNING *",
            tbl,
            cols.join(", "),
            vals.join(", "),
            conflict,
            excl.join(", ")
        )
    } else {
        format!(
            "INSERT INTO {} ({}) VALUES ({}) RETURNING *",
            tbl,
            cols.join(", "),
            vals.join(", ")
        )
    };
    out.push_str(&format!(
        "{}    let __s = __tx.prepare_cached(\"{}\").await.map_err(|_| TxFail::Db)?;\n\
         {}    let __row = __tx.query_one(&__s, &[{}]).await.map_err(|_| TxFail::Db)?;\n\
         {}    {} = {}::from_row(&__row);\n\
         {}}}\n",
        ind,
        sql,
        ind,
        binds.join(", "),
        ind,
        rvar,
        rp,
        ind
    ));
}

#[allow(clippy::too_many_arguments)]
fn emit_inline_pg_query(
    spec: &Spec,
    res_name: &str,
    filter_cols: &[String],
    filter_values: &[Option<Expr>],
    var_types: &[(String, String, ValueType, bool)],
    dest_vec: &str,
    ind: &str,
    out: &mut String,
) {
    let tbl = to_sql_quoted(res_name);
    let rp = to_pascal(res_name);
    let res = spec.resources.iter().find(|r| r.name == res_name);
    let mut where_parts = Vec::new();
    let mut bind_decls = Vec::new();
    let mut bind_refs = Vec::new();
    let mut p_idx = 1usize;

    for (i, col) in filter_cols.iter().enumerate() {
        if let Some(expr) = filter_values.get(i).and_then(|o| o.as_ref()) {
            let mut v = emit_rust_expr(expr, var_types, spec);
            if col == "state" && res.is_some_and(|r| !r.states.is_empty()) {
                bind_decls.push(format!("    let __qp_{} = ({}).as_str();", p_idx, v));
                where_parts.push(format!("state = ${}", p_idx));
                bind_refs.push(format!("&__qp_{} as &(dyn ToSql + Sync)", p_idx));
            } else {
                let is_ref_col = res
                    .and_then(|r| r.fields.iter().find(|f| f.name == *col))
                    .is_some_and(|f| matches!(f.ty, ValueType::Resource { .. }));
                if is_ref_col {
                    let expr_is_res = matches!(expr.ty, ValueType::Resource { .. })
                        || matches!(&expr.kind, ExprKind::Ident { name, .. } if var_types
                            .iter()
                            .rev()
                            .find(|(n, _, _, _)| n == name)
                            .is_some_and(|(_, _, ty, _)| matches!(ty, ValueType::Resource { .. })));
                    if expr_is_res {
                        v = format!("{}.id.as_str()", v);
                    }
                }
                bind_decls.push(format!("    let __qp_{} = {};", p_idx, v));
                where_parts.push(format!("{} = ${}", to_sql_ident(col), p_idx));
                bind_refs.push(format!("&__qp_{} as &(dyn ToSql + Sync)", p_idx));
            }
            p_idx += 1;
        }
    }

    let sql = if where_parts.is_empty() {
        format!("SELECT * FROM {}", tbl)
    } else {
        format!("SELECT * FROM {} WHERE {}", tbl, where_parts.join(" AND "))
    };
    out.push_str(&format!("{}let {}: Vec<{}> = {{\n", ind, dest_vec, rp));
    for bd in &bind_decls {
        out.push_str(&format!("{}{}\n", ind, bd));
    }
    out.push_str(&format!(
        "{}    let __qs = __tx.prepare_cached(\"{}\").await.map_err(|_| TxFail::Db)?;\n\
         {}    __tx.query(&__qs, &[{}]).await.map_err(|_| TxFail::Db)?.iter().map({}::from_row).collect()\n\
         {}}};\n",
        ind,
        sql,
        ind,
        bind_refs.join(", "),
        rp,
        ind
    ));
}

#[allow(clippy::too_many_arguments)]
fn emit_fused_parallel_batch(
    spec: &Spec,
    ap: &str,
    ret_ty: Option<&ValueType>,
    branches: &[Branch],
    batch: &[Stmt],
    var_types: &mut Vec<(String, String, ValueType, bool)>,
    ind: &str,
    out: &mut String,
) {
    let res_names: Vec<String> = (0..batch.len()).map(|i| format!("__pr_{}", i)).collect();
    out.push_str(&format!("{}let ({}) = {{\n", ind, res_names.join(", ")));
    for (_, rvar, ty, is_ref) in var_types.iter() {
        if matches!(ty, ValueType::Resource { .. }) {
            if *is_ref {
                out.push_str(&format!("{}    let {} = &*{};\n", ind, rvar, rvar));
            } else {
                out.push_str(&format!("{}    let {} = &{};\n", ind, rvar, rvar));
            }
        }
    }
    for (bi, st) in batch.iter().enumerate() {
        let (callee, args, retries) = match &st.kind {
            StmtKind::Call { callee, args, retries, .. }
            | StmtKind::LetCall { callee, args, retries, .. } => (callee, args, *retries),
            _ => unreachable!(),
        };
        let cp = to_pascal(callee);
        let csn = to_snake(callee);
        let callee_act = spec.actions.iter().find(|a| a.name == *callee);
        let call_args = build_fused_call_args(callee_act, args, var_types, spec, true);
        out.push_str(&format!(
            "{}    let __f_{} = async {{\n\
             {}        let mut __last = None;\n\
             {}        for _ in 0..={} {{\n\
             {}            let r = self.http_call_{}({}).await;\n\
             {}            let ok = r.outcome == {}Outcome::Ok;\n\
             {}            __last = Some(r);\n\
             {}            if ok {{ break; }}\n\
             {}        }}\n\
             {}        __last.unwrap()\n\
             {}    }};\n",
            ind, bi, ind, ind, retries, ind, csn, call_args, ind, cp, ind, ind, ind, ind, ind
        ));
    }
    let futs: Vec<String> = (0..batch.len()).map(|i| format!("__f_{}", i)).collect();
    out.push_str(&format!("{}    tokio::join!({})\n{}}};\n", ind, futs.join(", "), ind));

    for (bi, st) in batch.iter().enumerate() {
        let rname = &res_names[bi];
        match &st.kind {
            StmtKind::LetCall { var_name, callee, best_effort, .. } => {
                let cp = to_pascal(callee);
                let rvar = to_snake(var_name);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let c_ret = callee_act.and_then(|a| a.return_type.clone()).unwrap_or(ValueType::Int);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                if !is_be {
                    out.push_str(&format!("{}if {}.outcome != {}Outcome::Ok {{\n", ind, rname, cp));
                    emit_fused_failure_dispatch(
                        spec, ap, &cp, callee_act, ret_ty, branches, var_types, false, rname,
                        &format!("{}    ", ind), out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
                out.push_str(&format!(
                    "{}let mut {} = {}.value.unwrap_or_else(|| {});\n",
                    ind, rvar, rname, rust_zero_expr(&c_ret, true)
                ));
                var_types.push((var_name.clone(), rvar, c_ret, false));
            }
            StmtKind::Call { callee, best_effort, .. } => {
                let cp = to_pascal(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                if !is_be {
                    out.push_str(&format!("{}if {}.outcome != {}Outcome::Ok {{\n", ind, rname, cp));
                    emit_fused_failure_dispatch(
                        spec, ap, &cp, callee_act, ret_ty, branches, var_types, false, rname,
                        &format!("{}    ", ind), out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_fused_failure_dispatch(
    spec: &Spec,
    ap: &str,
    callee_pascal: &str,
    callee_act: Option<&ActionDecl>,
    ret_ty: Option<&ValueType>,
    caller_branches: &[Branch],
    var_types: &[(String, String, ValueType, bool)],
    in_comp: bool,
    res_ident: &str,
    ind: &str,
    out: &mut String,
) {
    let ret_none = if ret_ty.is_some() { ", value: None" } else { "" };
    let mut matched: Vec<(&ErrorCategory, &Branch)> = Vec::new();
    let mut seen_cats: HashSet<String> = HashSet::new();
    if let Some(ca) = callee_act {
        for cbr in &ca.branches {
            if !matches!(cbr.category, ErrorCategory::Timeout | ErrorCategory::Fault(_)) {
                continue;
            }
            if !seen_cats.insert(cbr.category.as_str().to_string()) {
                continue;
            }
            if let Some(caller_br) = caller_branches.iter().find(|b| b.category == cbr.category) {
                matched.push((&cbr.category, caller_br));
            }
        }
    }
    if matched.is_empty() {
        out.push_str(&format!(
            "{}return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }};\n",
            ind, ap, ap, ret_none
        ));
        return;
    }
    out.push_str(&format!("{}match {}.outcome {{\n", ind, res_ident));
    for (cat, caller_br) in matched {
        let cat_p = to_pascal(cat.as_str());
        out.push_str(&format!("{}    {}Outcome::{} => {{\n", ind, callee_pascal, cat_p));
        if !in_comp && !caller_br.body.is_empty() {
            let mut cv = var_types.to_vec();
            emit_fused_stmts(
                spec,
                ap,
                ret_ty,
                caller_branches,
                &caller_br.body,
                &mut cv,
                false,
                true,
                &format!("{}        ", ind),
                out,
            );
        }
        out.push_str(&format!(
            "{}        return {}Result {{ outcome: {}Outcome::{}{} }};\n{}    }}\n",
            ind, ap, ap, cat_p, ret_none, ind
        ));
    }
    out.push_str(&format!(
        "{}    _ => return {}Result {{ outcome: {}Outcome::ResourceUnavailable{} }},\n{}}}\n",
        ind, ap, ap, ret_none, ind
    ));
}

fn emit_fused_event_stmts(
    spec: &Spec,
    stmts: &[Stmt],
    var_types: &mut Vec<(String, String, ValueType, bool)>,
    in_tx: bool,
    ind: &str,
    out: &mut String,
) {
    for st in stmts {
        match &st.kind {
            StmtKind::Call { callee, args, retries, .. } => {
                let cp = to_pascal(callee);
                let csn = to_snake(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let call_args = build_fused_call_args(callee_act, args, var_types, spec, false);
                out.push_str(&format!(
                    "{}for _ in 0..={} {{ if self.http_call_{}({}).await.outcome == {}Outcome::Ok {{ break; }} }}\n",
                    ind, retries, csn, call_args, cp
                ));
            }
            StmtKind::Assign { target_name, field_name, value } => {
                let rvar = var_types
                    .iter()
                    .rev()
                    .find(|(n, _, _, _)| n == target_name)
                    .map(|(_, g, _, _)| g.clone())
                    .unwrap_or_else(|| to_snake(target_name));
                out.push_str(&format!(
                    "{}{}.{} = {};\n",
                    ind, rvar, to_snake(field_name), emit_rust_expr(value, var_types, spec)
                ));
                if in_tx {
                    if let Some((_, _, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == target_name)
                    {
                        if let Some(res) = spec.resources.iter().find(|r| r.name == *rname) {
                            emit_inline_pg_save(res, &rvar, ind, out);
                        }
                    }
                }
            }
            StmtKind::Tx { locks, body, .. } => {
                out.push_str(&format!(
                    "{}let __etx: Result<(), TxFail> = async {{\n\
                     {}    let __tx = self.pg.get().await.map_err(|_| TxFail::Db)?;\n\
                     {}    __tx.batch_execute(\"BEGIN\").await.map_err(|_| TxFail::Db)?;\n\
                     {}    let __eb: Result<(), TxFail> = async {{\n",
                    ind, ind, ind, ind
                ));
                let inner_ind = format!("{}        ", ind);
                for l in locks {
                    if let Some((_, rvar, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == l)
                    {
                        let tbl = to_sql_quoted(rname);
                        out.push_str(&format!(
                            "{}{{\n{}    let __ls = __tx.prepare_cached(\"SELECT 1 FROM {} WHERE id = $1 FOR UPDATE\").await.map_err(|_| TxFail::Db)?;\n{}    let __lid = {}.id.as_str();\n{}    __tx.query_opt(&__ls, &[&__lid]).await.map_err(|_| TxFail::Db)?;\n{}}}\n",
                            inner_ind, inner_ind, tbl, inner_ind, rvar, inner_ind, inner_ind
                        ));
                    }
                }
                let saved = var_types.len();
                emit_fused_event_stmts(spec, body, var_types, true, &inner_ind, out);
                var_types.truncate(saved);
                out.push_str(&format!(
                    "{}Ok(())\n{}    }}.await;\n{}    match __eb {{\n{}        Ok(()) => __tx.batch_execute(\"COMMIT\").await.map_err(|_| TxFail::Db),\n{}        Err(e) => {{ let _ = __tx.batch_execute(\"ROLLBACK\").await; Err(e) }}\n{}    }}\n{}}}.await;\n{}__etx.map_err(|_| ())?;\n",
                    inner_ind, ind, ind, ind, ind, ind, ind, ind
                ));
            }
            _ => {}
        }
    }
}

fn build_fused_call_args(
    callee: Option<&ActionDecl>,
    args: &[Expr],
    var_types: &[(String, String, ValueType, bool)],
    spec: &Spec,
    already_shared_ref: bool,
) -> String {
    let mut parts = Vec::new();
    if !args.is_empty() {
        for (i, a) in args.iter().enumerate() {
            let mut v = emit_rust_expr(a, var_types, spec);
            if let Some(p) = callee.and_then(|c| c.params.get(i)) {
                match &p.ty {
                    ValueType::Resource { .. } => {
                        if !already_shared_ref {
                            let is_ref = matches!(&a.kind, ExprKind::Ident { name, .. } if var_types
                                .iter()
                                .rev()
                                .find(|(n, _, _, _)| n == name)
                                .is_some_and(|(_, _, _, r)| *r));
                            v = if is_ref { format!("&*{}", v) } else { format!("&{}", v) };
                        }
                    }
                    ValueType::Key | ValueType::Actor => {
                        let is_owned = matches!(&a.kind, ExprKind::Ident { name, .. } if var_types
                            .iter()
                            .rev()
                            .find(|(n, _, _, _)| n == name)
                            .is_some_and(|(_, _, _, r)| !*r))
                            || matches!(&a.kind, ExprKind::Field { .. });
                        if is_owned {
                            v = format!("&{}", v);
                        }
                    }
                    _ => {}
                }
            }
            parts.push(v);
        }
    } else if let Some(c) = callee {
        for p in &c.params {
            parts.push(rust_zero_param(&p.ty));
        }
    }
    parts.join(", ")
}

fn emit_fused_perm_expr(e: &Expr, var_map: &[(String, String, ValueType)], spec: &Spec) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => format!("{}i64", n),
        ExprKind::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        ExprKind::Ident {
            name,
            system_idx,
            state_res_idx,
            state_val_idx,
        } => {
            if let Some(sidx) = system_idx {
                return format!("SYSTEM_{}", to_screaming(&spec.systems[*sidx].name));
            }
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                let rr = &spec.resources[*ri];
                return format!("{}State::{}", to_pascal(&rr.name), to_pascal(&rr.states[*si]));
            }
            if let Some((_, rv, ty)) = var_map.iter().find(|(n, _, _)| n == name) {
                if matches!(ty, ValueType::Resource { .. }) {
                    return format!("{}.id.as_str()", rv);
                }
                return rv.clone();
            }
            to_snake(name)
        }
        ExprKind::Field { target, field, .. } => {
            let base = match &target.kind {
                ExprKind::Ident { name, .. } => var_map
                    .iter()
                    .find(|(n, _, _)| n == name)
                    .map(|(_, r, _)| r.clone())
                    .unwrap_or_else(|| to_snake(name)),
                _ => emit_fused_perm_expr(target, var_map, spec),
            };
            format!("{}.{}", base, to_snake(field))
        }
        ExprKind::InGroup { actor, group_name, .. } => {
            format!(
                "self.check_group({}, Group::{})",
                emit_fused_perm_expr(actor, var_map, spec),
                to_pascal(group_name)
            )
        }
        ExprKind::RelCall { name, arg0, arg1, .. } => {
            format!(
                "self.check_rel_{}({}, {}).await",
                to_snake(name),
                emit_fused_perm_expr(arg0, var_map, spec),
                emit_fused_perm_expr(arg1, var_map, spec)
            )
        }
        ExprKind::Unary { op, operand } => {
            let inner = emit_fused_perm_expr(operand, var_map, spec);
            match op {
                UnaryOp::Not => format!("!({})", inner),
                UnaryOp::Neg => format!("-({})", inner),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => emit_binop(
            op,
            &emit_fused_perm_expr(lhs, var_map, spec),
            &emit_fused_perm_expr(rhs, var_map, spec),
        ),
        ExprKind::Quant { .. } => "true".to_string(),
    }
}

fn emit_rule_expr(e: &Expr, var_name: &str, r: &ResourceDecl, spec: &Spec) -> Option<String> {
    match &e.kind {
        ExprKind::IntLit(n) => Some(format!("{}i64", n)),
        ExprKind::BoolLit(b) => Some(if *b { "true" } else { "false" }.to_string()),
        ExprKind::Ident {
            name,
            state_res_idx,
            state_val_idx,
            ..
        } => {
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                let rr = &spec.resources[*ri];
                return Some(format!("{}State::{}", to_pascal(&rr.name), to_pascal(&rr.states[*si])));
            }
            if name == var_name {
                Some("self.id.as_str()".to_string())
            } else {
                None
            }
        }
        ExprKind::Field { target, field, .. } => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if name == var_name {
                    if field == "state" {
                        return Some("self.state".to_string());
                    }
                    if r.fields.iter().any(|f| &f.name == field) {
                        return Some(format!("self.{}", to_snake(field)));
                    }
                }
            }
            None
        }
        ExprKind::Unary { op, operand } => {
            let inner = emit_rule_expr(operand, var_name, r, spec)?;
            match op {
                UnaryOp::Not => Some(format!("!({})", inner)),
                UnaryOp::Neg => Some(format!("-({})", inner)),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = emit_rule_expr(lhs, var_name, r, spec)?;
            let r_s = emit_rule_expr(rhs, var_name, r, spec)?;
            Some(emit_binop(op, &l, &r_s))
        }
        _ => None,
    }
}

fn emit_rust_expr(
    e: &Expr,
    var_types: &[(String, String, ValueType, bool)],
    spec: &Spec,
) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => format!("{}i64", n),
        ExprKind::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        ExprKind::Ident {
            name,
            state_res_idx,
            state_val_idx,
            system_idx,
        } => {
            if let Some(sidx) = system_idx {
                return format!("SYSTEM_{}", to_screaming(&spec.systems[*sidx].name));
            }
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                let rr = &spec.resources[*ri];
                return format!("{}State::{}", to_pascal(&rr.name), to_pascal(&rr.states[*si]));
            }
            if let Some((_, rv, _, _)) = var_types.iter().rev().find(|(n, _, _, _)| n == name) {
                return rv.clone();
            }
            to_snake(name)
        }
        ExprKind::Field { target, field, .. } => {
            format!("{}.{}", emit_rust_expr(target, var_types, spec), to_snake(field))
        }
        ExprKind::Unary { op, operand } => {
            let inner = emit_rust_expr(operand, var_types, spec);
            match op {
                UnaryOp::Not => format!("!({})", inner),
                UnaryOp::Neg => format!("-({})", inner),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => emit_binop(
            op,
            &emit_rust_expr(lhs, var_types, spec),
            &emit_rust_expr(rhs, var_types, spec),
        ),
        _ => "true".to_string(),
    }
}

fn emit_binop(op: &BinaryOp, l: &str, r: &str) -> String {
    match op {
        BinaryOp::Implies => format!("(!({}) || ({}))", l, r),
        BinaryOp::And => format!("(({}) && ({}))", l, r),
        BinaryOp::Or => format!("(({}) || ({}))", l, r),
        BinaryOp::Add => format!("({} + {})", l, r),
        BinaryOp::Sub => format!("({} - {})", l, r),
        BinaryOp::Mul => format!("({} * {})", l, r),
        BinaryOp::Eq => format!("({} == {})", l, r),
        BinaryOp::Neq => format!("({} != {})", l, r),
        BinaryOp::Lt => format!("({} < {})", l, r),
        BinaryOp::Le => format!("({} <= {})", l, r),
        BinaryOp::Gt => format!("({} > {})", l, r),
        BinaryOp::Ge => format!("({} >= {})", l, r),
    }
}
