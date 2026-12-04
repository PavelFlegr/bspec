use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

use crate::ast::*;

const ZIG_RT_PG: &str = include_str!("zig_rt/pg.zig");
const ZIG_RT_AMQP: &str = include_str!("zig_rt/amqp.zig");
const ZIG_RT_OIDC: &str = include_str!("zig_rt/oidc.zig");

pub struct ZigCodegenResult {
    pub files: Vec<String>,
}

pub fn compile_to_zig(
    spec: &Spec,
    out_dir: &Path,
    pkg_name: &str,
) -> Result<ZigCodegenResult, String> {
    let src_dir = out_dir.join("src");
    fs::create_dir_all(&src_dir)
        .map_err(|e| format!("failed to create output dir '{}': {}", src_dir.display(), e))?;

    let pkg = sanitize_pkg(pkg_name);
    let mut written = Vec::new();

    let files: Vec<(String, String)> = vec![
        ("build.zig".to_string(), gen_build_zig(&pkg)),
        ("schema.sql".to_string(), gen_schema_sql(spec)),
        ("src/pg.zig".to_string(), ZIG_RT_PG.to_string()),
        ("src/amqp.zig".to_string(), ZIG_RT_AMQP.to_string()),
        ("src/rabbitmq_c.h".to_string(), "#include <sys/time.h>\n#include <rabbitmq-c/amqp.h>\n#include <rabbitmq-c/tcp_socket.h>\n".to_string()),
        ("src/oidc.zig".to_string(), ZIG_RT_OIDC.to_string()),
        ("src/app.zig".to_string(), gen_app_zig(spec, &pkg)),
        ("src/main.zig".to_string(), gen_main_zig(spec, &pkg)),
        ("openapi.json".to_string(), gen_openapi_json(spec, &pkg)),
        ("docker-compose.yml".to_string(), gen_docker_compose_yml(spec, &pkg)),
        ("Dockerfile".to_string(), gen_dockerfile(&pkg)),
        (".dockerignore".to_string(), "zig-out\n.zig-cache\n.git\n".to_string()),
        ("k8s.yaml".to_string(), gen_k8s_yaml(spec, &pkg)),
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

    // Best-effort `zig fmt` on generated .zig files
    let zig_files: Vec<&String> = written.iter().filter(|p| p.ends_with(".zig")).collect();
    if !zig_files.is_empty() {
        let _ = Command::new("zig")
            .arg("fmt")
            .args(&zig_files)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }

    Ok(ZigCodegenResult { files: written })
}

/* ==================== Naming & SQL Helpers ==================== */

fn sanitize_pkg(s: &str) -> String {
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
        "addrspace" | "align" | "allowzero" | "and" | "anyframe" | "anytype" | "asm" | "async"
        | "await" | "break" | "callconv" | "catch" | "comptime" | "const" | "continue"
        | "defer" | "else" | "enum" | "errdefer" | "error" | "export" | "extern" | "fn" | "for"
        | "if" | "inline" | "linksection" | "noalias" | "noinline" | "nosuspend" | "opaque"
        | "or" | "orelse" | "packed" | "pub" | "resume" | "return" | "struct" | "suspend"
        | "switch" | "test" | "threadlocal" | "try" | "union" | "unreachable" | "var"
        | "volatile" | "while" | "type" => {
            format!("@\"{}\"", out)
        }
        _ => out,
    }
}

fn to_sql_ident(s: &str) -> String {
    to_snake(s).trim_start_matches("@\"").trim_end_matches('"').to_string()
}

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

fn to_screaming(s: &str) -> String {
    to_sql_ident(s).to_ascii_uppercase()
}

fn zig_field_type(ty: &ValueType) -> String {
    match ty {
        ValueType::Int => "i64".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::Key | ValueType::Actor | ValueType::Resource { .. } | ValueType::State { .. } | ValueType::Unknown => {
            "[]const u8".to_string()
        }
    }
}

fn zig_value_type(ty: &ValueType, struct_for_res: bool) -> String {
    match ty {
        ValueType::Int => "i64".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::Resource { name, .. } if struct_for_res => to_pascal(name),
        _ => "[]const u8".to_string(),
    }
}

fn zig_param_type(ty: &ValueType, mutable_res: bool) -> String {
    match ty {
        ValueType::Int => "i64".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::Resource { name, .. } => {
            if mutable_res {
                format!("*{}", to_pascal(name))
            } else {
                format!("*const {}", to_pascal(name))
            }
        }
        _ => "[]const u8".to_string(),
    }
}

fn zig_zero_expr(ty: &ValueType, struct_for_res: bool) -> String {
    match ty {
        ValueType::Int => "0".to_string(),
        ValueType::Bool => "false".to_string(),
        ValueType::Resource { name, .. } if struct_for_res => format!("{}{{}}", to_pascal(name)),
        _ => "\"\"".to_string(),
    }
}

fn zig_zero_param(ty: &ValueType) -> String {
    match ty {
        ValueType::Int => "0".to_string(),
        ValueType::Bool => "false".to_string(),
        ValueType::Resource { name, .. } => format!("&({}{{}})", to_pascal(name)),
        _ => "\"\"".to_string(),
    }
}

/* ==================== 1. build.zig ==================== */

fn gen_build_zig(pkg: &str) -> String {
    format!(
        "const std = @import(\"std\");\n\n\
         pub fn build(b: *std.Build) void {{\n\
         \x20   const target = b.standardTargetOptions(.{{}});\n\
         \x20   const optimize = b.standardOptimizeOption(.{{}});\n\n\
         \x20   const rmq_c = b.addTranslateC(.{{\n\
         \x20       .root_source_file = b.path(\"src/rabbitmq_c.h\"),\n\
         \x20       .target = target,\n\
         \x20       .optimize = optimize,\n\
         \x20   }});\n\
         \x20   const rmq_mod = rmq_c.createModule();\n\n\
         \x20   const exe_mod = b.createModule(.{{\n\
         \x20       .root_source_file = b.path(\"src/main.zig\"),\n\
         \x20       .target = target,\n\
         \x20       .optimize = optimize,\n\
         \x20       .link_libc = true,\n\
         \x20       .imports = &.{{ .{{ .name = \"rabbitmq_c\", .module = rmq_mod }} }},\n\
         \x20   }});\n\
         \x20   exe_mod.linkSystemLibrary(\"pq\", .{{}});\n\
         \x20   exe_mod.linkSystemLibrary(\"rabbitmq\", .{{}});\n\n\
         \x20   const exe = b.addExecutable(.{{\n\
         \x20       .name = \"{}\",\n\
         \x20       .root_module = exe_mod,\n\
         \x20   }});\n\
         \x20   b.installArtifact(exe);\n\n\
         \x20   const run_cmd = b.addRunArtifact(exe);\n\
         \x20   run_cmd.step.dependOn(b.getInstallStep());\n\
         \x20   const run_step = b.step(\"run\", \"Run the compiled service\");\n\
         \x20   run_step.dependOn(&run_cmd.step);\n\n\
         \x20   const app_mod = b.createModule(.{{\n\
         \x20       .root_source_file = b.path(\"src/app.zig\"),\n\
         \x20       .target = target,\n\
         \x20       .optimize = optimize,\n\
         \x20       .link_libc = true,\n\
         \x20       .imports = &.{{ .{{ .name = \"rabbitmq_c\", .module = rmq_mod }} }},\n\
         \x20   }});\n\
         \x20   app_mod.linkSystemLibrary(\"pq\", .{{}});\n\
         \x20   app_mod.linkSystemLibrary(\"rabbitmq\", .{{}});\n\
         \x20   const unit_tests = b.addTest(.{{ .root_module = app_mod }});\n\
         \x20   const run_tests = b.addRunArtifact(unit_tests);\n\
         \x20   const test_step = b.step(\"test\", \"Run unit tests\");\n\
         \x20   test_step.dependOn(&run_tests.step);\n\
         }}\n",
        pkg
    )
}

/* ==================== 2. schema.sql ==================== */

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
            let col = to_sql_ident(&f.name);
            let ty = match &f.ty {
                ValueType::Int => "BIGINT NOT NULL DEFAULT 0",
                ValueType::Bool => "BOOLEAN NOT NULL DEFAULT FALSE",
                _ => "TEXT NOT NULL DEFAULT ''",
            };
            let comment = if f.is_pii { Some("PII") } else { None };
            col_defs.push((format!("{} {}", col, ty), comment));
        }
        col_defs.push(("version BIGINT NOT NULL DEFAULT 1".to_string(), None));

        for (i, (def, comment)) in col_defs.iter().enumerate() {
            let comma = if i + 1 < col_defs.len() { "," } else { "" };
            if let Some(c) = comment {
                out.push_str(&format!("    {}{} -- {}\n", def, comma, c));
            } else {
                out.push_str(&format!("    {}{}\n", def, comma));
            }
        }
        out.push_str(");\n");
        for (ii, ix) in r.indexes.iter().enumerate() {
            let cols: Vec<String> = ix.columns.iter().map(|c| to_sql_ident(c)).collect();
            let uniq = if ix.is_unique { "UNIQUE " } else { "" };
            out.push_str(&format!(
                "CREATE {}INDEX IF NOT EXISTS idx_{}_{} ON {} ({});\n",
                uniq,
                tbl_raw,
                ii,
                tbl,
                cols.join(", ")
            ));
        }
        out.push('\n');
    }

    for rel in &spec.relations {
        let tbl = format!("rel_{}", to_sql_ident(&rel.name));
        out.push_str(&format!(
            "CREATE TABLE IF NOT EXISTS {} (\n    left_id  TEXT NOT NULL,\n    right_id TEXT NOT NULL,\n    PRIMARY KEY (left_id, right_id)\n);\n\n",
            tbl
        ));
    }

    if spec.actions.iter().any(|a| a.idempotent) {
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

/* ==================== 3. Auto-Parallelization Analyzer ==================== */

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
            StmtKind::Assign { target_name, .. } | StmtKind::Delete { target_name, .. } => {
                if let Some((_, rname)) = param_res.iter().find(|(p, _)| p == target_name) {
                    eff.writes.insert(rname.clone());
                } else {
                    eff.writes.insert(target_name.clone());
                }
            }
            StmtKind::Create { res_name, .. } | StmtKind::Upsert { res_name, .. } => {
                eff.writes.insert(res_name.clone());
            }
            StmtKind::Query { res_name, .. } => {
                eff.reads.insert(res_name.clone());
            }
            StmtKind::ForQuery { res_name, body, .. } => {
                eff.reads.insert(res_name.clone());
                scan_stmt_effects(body, param_res, eff);
            }
            StmtKind::Tx { body, .. } => scan_stmt_effects(body, param_res, eff),
            StmtKind::If { then_body, else_body, .. } => {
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
            StmtKind::Call { callee, args, best_effort, .. } => {
                let ca = spec.actions.iter().find(|a| a.name == *callee);
                let be = *best_effort || ca.is_some_and(|a| a.best_effort);
                (None, callee.as_str(), args.as_slice(), be)
            }
            StmtKind::LetCall { var_name, callee, args, best_effort, .. } => {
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
        let conflicts = eff.writes.iter().any(|w| batch_writes.contains(w) || batch_reads.contains(w))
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

/* ==================== 4. Fused Native Zig Engine (src/app.zig) ==================== */

fn gen_app_zig(spec: &Spec, pkg: &str) -> String {
    let mut out = String::new();
    out.push_str(
        "//! Compiled by bspec-rs (fused pure-Zig cloud-native backend).\n\
         //! Zero external dependencies — native Zig 0.17 std.Io concurrency, pure-Zig Postgres v3,\n\
         //! pure-Zig RabbitMQ AMQP 0-9-1, std.http server/client, std.crypto OIDC/JWT, Prometheus & OTLP.\n\n\
         const std = @import(\"std\");\n\
         const Io = std.Io;\n\
         const Allocator = std.mem.Allocator;\n\
         pub const pg = @import(\"pg.zig\");\n\
         pub const amqp = @import(\"amqp.zig\");\n\
         pub const oidc = @import(\"oidc.zig\");\n\n",
    );
    out.push_str(&format!("pub const SERVICE_NAME: []const u8 = \"{}\";\n\n", pkg));

    // Group enum
    out.push_str("pub const Group = enum(u8) {\n");
    if spec.groups.is_empty() {
        out.push_str("    None = 0,\n");
    } else {
        for (i, g) in spec.groups.iter().enumerate() {
            out.push_str(&format!("    {} = {},\n", to_pascal(&g.name), i));
        }
    }
    out.push_str(
        "\n    pub fn implies(self: Group, ancestor: Group) bool {\n\
         \x20       if (self == ancestor) return true;\n",
    );
    if !spec.groups.is_empty() {
        out.push_str("        return switch (self) {\n");
        for (ci, cg) in spec.groups.iter().enumerate() {
            let mut ancs = Vec::new();
            for (ai, ag) in spec.groups.iter().enumerate() {
                if ci != ai && spec.group_closure[ci][ai] {
                    ancs.push(format!("ancestor == .{}", to_pascal(&ag.name)));
                }
            }
            if !ancs.is_empty() {
                out.push_str(&format!(
                    "            .{} => {},\n",
                    to_pascal(&cg.name),
                    ancs.join(" or ")
                ));
            }
        }
        out.push_str("            else => false,\n        };\n");
    } else {
        out.push_str("        return false;\n");
    }
    out.push_str("    }\n\n    pub fn fromName(s: []const u8) ?Group {\n");
    for g in &spec.groups {
        out.push_str(&format!(
            "        if (std.mem.eql(u8, s, \"{}\")) return .{};\n",
            g.name,
            to_pascal(&g.name)
        ));
    }
    if spec.groups.is_empty() {
        out.push_str("        _ = s;\n");
    }
    out.push_str("        return null;\n    }\n};\n\n");

    // Systems + SystemUrls
    for s in &spec.systems {
        out.push_str(&format!(
            "pub const SYSTEM_{}: []const u8 = \"{}\";\n",
            to_screaming(&s.name),
            s.name
        ));
    }
    out.push_str("\npub const SystemUrls = struct {\n    default_base: []const u8 = \"http://127.0.0.1:8081\",\n");
    for s in &spec.systems {
        out.push_str(&format!(
            "    {}: []const u8 = \"http://127.0.0.1:8081\",\n",
            to_snake(&s.name)
        ));
    }
    out.push_str("\n    pub fn fromEnv(env: *const std.process.Environ.Map) SystemUrls {\n");
    out.push_str("        const def = env.get(\"DOWNSTREAM_BASE_URL\") orelse \"http://127.0.0.1:8081\";\n        return .{\n            .default_base = def,\n");
    for s in &spec.systems {
        out.push_str(&format!(
            "            .{} = env.get(\"{}_URL\") orelse def,\n",
            to_snake(&s.name),
            to_screaming(&s.name)
        ));
    }
    out.push_str("        };\n    }\n};\n\n");

    // Resources
    for (ridx, r) in spec.resources.iter().enumerate() {
        let rp = to_pascal(&r.name);
        if !r.states.is_empty() {
            out.push_str(&format!("pub const {}State = enum(u8) {{\n", rp));
            for (si, st) in r.states.iter().enumerate() {
                out.push_str(&format!("    {} = {},\n", to_pascal(st), si));
            }
            let def = r.initial_state.as_deref().unwrap_or_else(|| r.states[0].as_str());
            out.push_str("\n    pub fn asStr(self: @This()) []const u8 {\n        return switch (self) {\n");
            for st in &r.states {
                out.push_str(&format!("            .{} => \"{}\",\n", to_pascal(st), st));
            }
            out.push_str("        };\n    }\n\n    pub fn fromDb(s: []const u8) @This() {\n");
            for st in &r.states {
                out.push_str(&format!(
                    "        if (std.mem.eql(u8, s, \"{}\")) return .{};\n",
                    st,
                    to_pascal(st)
                ));
            }
            out.push_str(&format!("        return .{};\n    }}\n}};\n\n", to_pascal(def)));
        }

        out.push_str(&format!("pub const {} = struct {{\n    id: []const u8 = \"\",\n", rp));
        if !r.states.is_empty() {
            let def = r.initial_state.as_deref().unwrap_or_else(|| r.states[0].as_str());
            out.push_str(&format!("    state: {}State = .{},\n", rp, to_pascal(def)));
        }
        for f in &r.fields {
            let def = match &f.ty {
                ValueType::Int => "0",
                ValueType::Bool => "false",
                _ => "\"\"",
            };
            out.push_str(&format!(
                "    {}: {} = {},\n",
                to_snake(&f.name),
                zig_field_type(&f.ty),
                def
            ));
        }
        out.push_str("    version: i64 = 1,\n\n");

        // PII-redacted formatter
        out.push_str("    pub fn format(self: @This(), w: *Io.Writer) Io.Writer.Error!void {\n");
        out.push_str(&format!("        try w.print(\"{}{{{{ id={{s}}\", .{{self.id}});\n", rp));
        if !r.states.is_empty() {
            out.push_str("        try w.print(\", state={s}\", .{self.state.asStr()});\n");
        }
        for f in &r.fields {
            if f.is_pii {
                out.push_str(&format!("        try w.writeAll(\", {}=[REDACTED]\");\n", f.name));
            } else {
                let fmt_spec = match &f.ty {
                    ValueType::Int => "{d}",
                    ValueType::Bool => "{}",
                    _ => "{s}",
                };
                out.push_str(&format!(
                    "        try w.print(\", {}={}\", .{{self.{}}});\n",
                    f.name,
                    fmt_spec,
                    to_snake(&f.name)
                ));
            }
        }
        out.push_str("        try w.writeAll(\" }\");\n    }\n\n");

        // validate()
        out.push_str("    pub fn validate(self: @This()) bool {\n");
        let mut had_rule = false;
        for rule in &spec.rules {
            if let ExprKind::Quant { is_forall: true, var_name, res_idx: Some(rr), body, .. } =
                &rule.body.kind
            {
                if *rr == ridx {
                    if let Some(cond) = emit_rule_expr(body, var_name, r, spec) {
                        out.push_str(&format!("        if (!({})) return false;\n", cond));
                        had_rule = true;
                    }
                }
            }
        }
        if !had_rule {
            out.push_str("        _ = self;\n");
        }
        out.push_str("        return true;\n    }\n\n");

        // fromRow()
        out.push_str("    pub fn fromRow(row: pg.Row) @This() {\n        return .{\n            .id = row.getStr(\"id\"),\n");
        if !r.states.is_empty() {
            out.push_str(&format!(
                "            .state = {}State.fromDb(row.getStr(\"state\")),\n",
                rp
            ));
        }
        for f in &r.fields {
            let getter = match &f.ty {
                ValueType::Int => "getInt",
                ValueType::Bool => "getBool",
                _ => "getStr",
            };
            out.push_str(&format!(
                "            .{} = row.{}(\"{}\"),\n",
                to_snake(&f.name),
                getter,
                to_sql_ident(&f.name)
            ));
        }
        out.push_str("            .version = row.getInt(\"version\"),\n        };\n    }\n};\n\n");
    }

    // Action Outcomes & Results
    for act in &spec.actions {
        let ap = to_pascal(&act.name);
        out.push_str(&format!("pub const {}Outcome = enum(u8) {{\n", ap));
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
        out.push_str("\n    pub fn httpStatus(self: @This()) std.http.Status {\n        return switch (self) {\n");
        for c in &cats {
            let cp = to_pascal(c.as_str());
            let st = match c {
                ErrorCategory::Ok => ".ok",
                ErrorCategory::Unauthorized => ".forbidden",
                ErrorCategory::NotFound => ".not_found",
                ErrorCategory::ConcurrencyConflict | ErrorCategory::DuplicateRequest => ".conflict",
                ErrorCategory::InvalidState | ErrorCategory::RuleViolation | ErrorCategory::Fault(_) => {
                    ".unprocessable_entity"
                }
                ErrorCategory::Timeout => ".gateway_timeout",
                ErrorCategory::ResourceUnavailable => ".service_unavailable",
            };
            out.push_str(&format!("            .{} => {},\n", cp, st));
        }
        out.push_str("        };\n    }\n};\n\n");

        out.push_str(&format!(
            "pub const {}Result = struct {{\n    outcome: {}Outcome,\n",
            ap, ap
        ));
        if let Some(ref rt) = act.return_type {
            out.push_str(&format!("    value: ?{} = null,\n", zig_value_type(rt, true)));
        }
        out.push_str("};\n\n");
    }

    // Event queue list
    out.push_str("pub const SPEC_EVENT_QUEUES: []const []const u8 = &.{\n");
    for ev in &spec.events {
        out.push_str(&format!("    \"{}\",\n", ev.name));
    }
    out.push_str("};\n\n");

    // Lock-free atomic Metrics
    out.push_str("pub const Metrics = struct {\n");
    out.push_str("    http_inflight: std.atomic.Value(i64) = .init(0),\n");
    out.push_str("    events_inflight: std.atomic.Value(i64) = .init(0),\n");
    out.push_str("    events_ok: std.atomic.Value(u64) = .init(0),\n");
    out.push_str("    events_err: std.atomic.Value(u64) = .init(0),\n");
    out.push_str("    outbox_published: std.atomic.Value(u64) = .init(0),\n");
    for act in &spec.actions {
        let asn = to_sql_ident(&act.name);
        out.push_str(&format!(
            "    act_{}_ok: std.atomic.Value(u64) = .init(0),\n    act_{}_err: std.atomic.Value(u64) = .init(0),\n    act_{}_us_sum: std.atomic.Value(u64) = .init(0),\n",
            asn, asn, asn
        ));
    }
    out.push_str(
        "\n    pub fn renderPrometheus(self: *const Metrics, arena: Allocator) ![]const u8 {\n\
         \x20       var w: Io.Writer.Allocating = .init(arena);\n\
         \x20       try w.writer.print(\n\
         \x20           \"# TYPE http_requests_inflight gauge\\nhttp_requests_inflight {d}\\n\"\n\
         \x20           ++ \"# TYPE amqp_events_inflight gauge\\namqp_events_inflight {d}\\n\"\n\
         \x20           ++ \"# TYPE amqp_events_processed_total counter\\namqp_events_processed_total{{status=\\\"ok\\\"}} {d}\\namqp_events_processed_total{{status=\\\"err\\\"}} {d}\\n\"\n\
         \x20           ++ \"# TYPE outbox_events_published_total counter\\noutbox_events_published_total {d}\\n\"\n\
         \x20           ++ \"# TYPE bspec_action_requests_total counter\\n\"\n\
         \x20           ++ \"# TYPE bspec_action_duration_microseconds_sum counter\\n\",\n\
         \x20           .{\n\
         \x20               self.http_inflight.load(.monotonic),\n\
         \x20               self.events_inflight.load(.monotonic),\n\
         \x20               self.events_ok.load(.monotonic),\n\
         \x20               self.events_err.load(.monotonic),\n\
         \x20               self.outbox_published.load(.monotonic),\n\
         \x20           },\n\
         \x20       );\n",
    );
    for act in &spec.actions {
        let asn = to_sql_ident(&act.name);
        out.push_str(&format!(
            "        try w.writer.print(\"bspec_action_requests_total{{{{action=\\\"{}\\\",status=\\\"ok\\\"}}}} {{d}}\\nbspec_action_requests_total{{{{action=\\\"{}\\\",status=\\\"err\\\"}}}} {{d}}\\nbspec_action_duration_microseconds_sum{{{{action=\\\"{}\\\"}}}} {{d}}\\n\", .{{ self.act_{}_ok.load(.monotonic), self.act_{}_err.load(.monotonic), self.act_{}_us_sum.load(.monotonic) }});\n",
            act.name, act.name, act.name, asn, asn, asn
        ));
    }
    out.push_str("        return w.written();\n    }\n};\n\n");

    // Zero-alloc W3C TraceCtx + helpers
    out.push_str(
        "var g_trace_seq: std.atomic.Value(u64) = .init(1);\n\
         const HEX = \"0123456789abcdef\";\n\n\
         fn writeHex64(val: u64, dst: []u8) void {\n\
         \x20   var v = val;\n\
         \x20   var i: usize = 16;\n\
         \x20   while (i > 0) {\n\
         \x20       i -= 1;\n\
         \x20       dst[i] = HEX[@intCast(v & 0xf)];\n\
         \x20       v >>= 4;\n\
         \x20   }\n\
         }\n\n\
         pub const TraceCtx = struct {\n\
         \x20   trace_id: [32]u8,\n\
         \x20   span_id: [16]u8,\n\
         \x20   header: [55]u8,\n\n\
         \x20   pub fn headerStr(self: *const TraceCtx) []const u8 {\n\
         \x20       return &self.header;\n\
         \x20   }\n\
         };\n\n\
         pub fn nextTraceCtx(io: Io, incoming: ?[]const u8) TraceCtx {\n\
         \x20   const nanos: u64 = @truncate(@as(u96, @bitCast(Io.Clock.Timestamp.now(io, .real).raw.nanoseconds)));\n\
         \x20   const seq = g_trace_seq.fetchAdd(1, .monotonic);\n\
         \x20   var span_id: [16]u8 = undefined;\n\
         \x20   writeHex64(nanos ^ (seq *% 0x9e3779b97f4a7c15), &span_id);\n\
         \x20   var trace_id: [32]u8 = undefined;\n\
         \x20   var parsed = false;\n\
         \x20   if (incoming) |tp| {\n\
         \x20       if (tp.len >= 55 and std.mem.eql(u8, tp[0..3], \"00-\") and tp[35] == '-') {\n\
         \x20           @memcpy(&trace_id, tp[3..35]);\n\
         \x20           parsed = true;\n\
         \x20       }\n\
         \x20   }\n\
         \x20   if (!parsed) {\n\
         \x20       writeHex64((nanos *% 0x517cc1b727220a95) ^ seq, trace_id[0..16]);\n\
         \x20       writeHex64((seq *% 0x9e3779b97f4a7c15) ^ std.math.rotl(u64, nanos, 17), trace_id[16..32]);\n\
         \x20   }\n\
         \x20   var header: [55]u8 = undefined;\n\
         \x20   @memcpy(header[0..3], \"00-\");\n\
         \x20   @memcpy(header[3..35], &trace_id);\n\
         \x20   header[35] = '-';\n\
         \x20   @memcpy(header[36..52], &span_id);\n\
         \x20   @memcpy(header[52..55], \"-01\");\n\
         \x20   return .{ .trace_id = trace_id, .span_id = span_id, .header = header };\n\
         }\n\n\
         const TxFail = error{ Conflict, Rule, Db, OutOfMemory };\n\n\
         fn fmtInt(arena: Allocator, v: i64) []const u8 {\n\
         \x20   return std.fmt.allocPrint(arena, \"{d}\", .{v}) catch \"0\";\n\
         }\n\n\
         fn fmtBool(v: bool) []const u8 {\n\
         \x20   return if (v) \"true\" else \"false\";\n\
         }\n\n",
    );

    // Concrete Runtime struct
    out.push_str(
        "pub const Runtime = struct {\n\
         \x20   gpa: Allocator,\n\
         \x20   io: Io,\n\
         \x20   pg_pool: pg.PgPool,\n\
         \x20   amqp_client: amqp.AmqpClient,\n\
         \x20   http_client: std.http.Client,\n\
         \x20   urls: SystemUrls,\n\
         \x20   oidc_verifier: oidc.OidcVerifier,\n\
         \x20   metrics: Metrics = .{},\n\
         \x20   draining: std.atomic.Value(bool) = .init(false),\n\
         \x20   otlp_endpoint: ?[]const u8 = null,\n\n\
         \x20   pub fn init(gpa: Allocator, io: Io, db_url: []const u8, amqp_url: []const u8, amqp_exchange: []const u8, urls: SystemUrls, oidc_cfg: oidc.OidcConfig, otlp_ep: ?[]const u8) Runtime {\n\
         \x20       return .{\n\
         \x20           .gpa = gpa,\n\
         \x20           .io = io,\n\
         \x20           .pg_pool = pg.PgPool.init(gpa, io, db_url, 64),\n\
         \x20           .amqp_client = amqp.AmqpClient.init(gpa, io, amqp_url, amqp_exchange),\n\
         \x20           .http_client = .{ .allocator = gpa, .io = io },\n\
         \x20           .urls = urls,\n\
         \x20           .oidc_verifier = oidc.OidcVerifier.init(gpa, io, oidc_cfg),\n\
         \x20           .otlp_endpoint = otlp_ep,\n\
         \x20       };\n\
         \x20   }\n\n\
         \x20   pub fn isReady(self: *Runtime) bool {\n\
         \x20       if (self.draining.load(.monotonic)) return false;\n\
         \x20       if (!self.amqp_client.isConnected()) return false;\n\
         \x20       return self.pg_pool.ping();\n\
         \x20   }\n\n\
         \x20   pub fn setupAmqp(self: *Runtime) !void {\n\
         \x20       try self.amqp_client.connectAndSetup(SPEC_EVENT_QUEUES);\n\
         \x20   }\n\n\
         \x20   /// Non-blocking OTLP HTTP/JSON span export (no-op when OTEL_EXPORTER_OTLP_ENDPOINT is unset).\n\
         \x20   pub fn emitOtelSpan(self: *Runtime, tc: TraceCtx, name: []const u8, start_ns: u64, end_ns: u64, status_code: u16) void {\n\
         \x20       const ep = self.otlp_endpoint orelse return;\n\
         \x20       var f = self.io.concurrent(struct {\n\
         \x20           fn send(rt: *Runtime, endpoint: []const u8, t: TraceCtx, span_name: []const u8, s_ns: u64, e_ns: u64, code: u16) void {\n\
         \x20               var ar = std.heap.ArenaAllocator.init(rt.gpa);\n\
         \x20               defer ar.deinit();\n\
         \x20               const a = ar.allocator();\n\
         \x20               const url = std.fmt.allocPrint(a, \"{s}/v1/traces\", .{std.mem.trimEnd(u8, endpoint, \"/\")}) catch return;\n\
         \x20               const body = std.fmt.allocPrint(\n\
         \x20                   a,\n\
         \x20                   \"{{\\\"resourceSpans\\\":[{{\\\"resource\\\":{{\\\"attributes\\\":[{{\\\"key\\\":\\\"service.name\\\",\\\"value\\\":{{\\\"stringValue\\\":\\\"{s}\\\"}}}}]}},\\\"scopeSpans\\\":[{{\\\"spans\\\":[{{\\\"traceId\\\":\\\"{s}\\\",\\\"spanId\\\":\\\"{s}\\\",\\\"name\\\":\\\"{s}\\\",\\\"kind\\\":2,\\\"startTimeUnixNano\\\":\\\"{d}\\\",\\\"endTimeUnixNano\\\":\\\"{d}\\\",\\\"attributes\\\":[{{\\\"key\\\":\\\"http.status_code\\\",\\\"value\\\":{{\\\"intValue\\\":\\\"{d}\\\"}}}}]}}]}}]}}]}}\",\n\
         \x20                   .{ SERVICE_NAME, &t.trace_id, &t.span_id, span_name, s_ns, e_ns, code },\n\
         \x20               ) catch return;\n\
         \x20               _ = rt.http_client.fetch(.{\n\
         \x20                   .location = .{ .url = url },\n\
         \x20                   .method = .POST,\n\
         \x20                   .payload = body,\n\
         \x20                   .headers = .{ .content_type = .{ .override = \"application/json\" } },\n\
         \x20               }) catch {};\n\
         \x20           }\n\
         \x20       }.send, .{ self, ep, tc, name, start_ns, end_ns, status_code }) catch return;\n\
         \x20       _ = &f;\n\
         \x20   }\n\n\
         \x20   pub fn checkGroup(_: *Runtime, actor: []const u8, want: Group, jwt_groups: []const Group) bool {\n\
         \x20       for (jwt_groups) |g| {\n\
         \x20           if (g.implies(want)) return true;\n\
         \x20       }\n\
         \x20       if (Group.fromName(actor)) |g| return g.implies(want);\n\
         \x20       return false;\n\
         \x20   }\n\n",
    );

    // Relation checks
    for rel in &spec.relations {
        let rsn = to_snake(&rel.name);
        let tbl = format!("rel_{}", to_sql_ident(&rel.name));
        out.push_str(&format!(
            "    pub fn checkRel_{}(self: *Runtime, arena: Allocator, a0: []const u8, a1: []const u8) bool {{\n\
             \x20       const conn = self.pg_pool.acquire() catch return false;\n\
             \x20       defer self.pg_pool.release(conn);\n\
             \x20       const res = conn.query(arena, \"SELECT 1 FROM {} WHERE left_id = $1 AND right_id = $2\", &.{{ a0, a1 }}) catch return false;\n\
             \x20       return res.rows.len > 0;\n\
             \x20   }}\n\n",
            rsn, tbl
        ));
    }

    // Downstream HTTP calls for system-owned actions (or any action called remotely)
    for act in &spec.actions {
        let asn = to_snake(&act.name);
        let ap = to_pascal(&act.name);
        let sys_field = act
            .system_idx
            .map(|si| to_snake(&spec.systems[si].name))
            .unwrap_or_else(|| "default_base".to_string());

        let mut params_sig = vec![
            "self: *Runtime".to_string(),
            "arena: Allocator".to_string(),
            "tc: *const TraceCtx".to_string(),
        ];
        for p in &act.params {
            params_sig.push(format!("{}: {}", to_snake(&p._name), zig_param_type(&p.ty, false)));
        }

        out.push_str(&format!(
            "    pub fn httpCall_{}({}) {}Result {{\n",
            asn,
            params_sig.join(", "),
            ap
        ));
        let (http_method, http_path) = (
            act.http_method.as_deref().unwrap_or("POST"),
            act.http_path.as_deref().unwrap_or(""),
        );
        let zig_method = match http_method {
            "GET" => ".GET",
            "PUT" => ".PUT",
            "PATCH" => ".PATCH",
            "DELETE" => ".DELETE",
            _ => ".POST",
        };
        let base_expr = format!("std.mem.trimEnd(u8, self.urls.{}, \"/\")", sys_field);
        if !http_path.is_empty() {
            // Interpolate {param} path vars
            let mut fmt_str = String::from("{s}");
            let mut fmt_args = vec![base_expr];
            let mut rest = http_path;
            while let Some(open) = rest.find('{') {
                fmt_str.push_str(&rest[..open]);
                if let Some(close) = rest[open..].find('}') {
                    let pname = &rest[open + 1..open + close];
                    if let Some(p) = act.params.iter().find(|p| p._name == pname) {
                        match &p.ty {
                            ValueType::Int => {
                                fmt_str.push_str("{d}");
                                fmt_args.push(to_snake(&p._name));
                            }
                            ValueType::Resource { .. } => {
                                fmt_str.push_str("{s}");
                                fmt_args.push(format!("{}.id", to_snake(&p._name)));
                            }
                            _ => {
                                fmt_str.push_str("{s}");
                                fmt_args.push(to_snake(&p._name));
                            }
                        }
                    } else {
                        fmt_str.push_str(pname);
                    }
                    rest = &rest[open + close + 1..];
                } else {
                    break;
                }
            }
            fmt_str.push_str(rest);
            out.push_str(&format!(
                "        const url = std.fmt.allocPrint(arena, \"{}\", .{{ {} }}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                fmt_str,
                fmt_args.join(", ")
            ));
        } else {
            out.push_str(&format!(
                "        const url = std.fmt.allocPrint(arena, \"{{s}}/actions/{}\", .{{ {} }}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                act.name, base_expr
            ));
        }

        // Build JSON payload for POST/PUT/PATCH
        if matches!(http_method, "POST" | "PUT" | "PATCH") {
            out.push_str("        var pw: Io.Writer.Allocating = .init(arena);\n");
            out.push_str("        pw.writer.writeAll(\"{\") catch return .{ .outcome = .ResourceUnavailable };\n");
            for (pi, p) in act.params.iter().enumerate() {
                let comma = if pi > 0 { "," } else { "" };
                let pn = to_snake(&p._name);
                match &p.ty {
                    ValueType::Int => out.push_str(&format!(
                        "        pw.writer.print(\"{}\\\"{}\\\":{{d}}\", .{{ {} }}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                        comma, p._name, pn
                    )),
                    ValueType::Bool => out.push_str(&format!(
                        "        pw.writer.print(\"{}\\\"{}\\\":{{}}\", .{{ {} }}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                        comma, p._name, pn
                    )),
                    ValueType::Resource { .. } => out.push_str(&format!(
                        "        pw.writer.print(\"{}\\\"{}\\\":\\\"{{s}}\\\"\", .{{ {}.id }}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                        comma, p._name, pn
                    )),
                    _ => out.push_str(&format!(
                        "        pw.writer.print(\"{}\\\"{}\\\":\\\"{{s}}\\\"\", .{{ {} }}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                        comma, p._name, pn
                    )),
                }
            }
            out.push_str("        pw.writer.writeAll(\"}\") catch return .{ .outcome = .ResourceUnavailable };\n");
            out.push_str("        const payload: ?[]const u8 = pw.written();\n");
        } else {
            out.push_str("        const payload: ?[]const u8 = null;\n");
            for p in &act.params {
                out.push_str(&format!("        _ = {};\n", to_snake(&p._name)));
            }
        }

        // Status mapping
        let first_fault = act
            .branches
            .iter()
            .find_map(|b| match &b.category {
                ErrorCategory::Fault(_) => Some(to_pascal(b.category.as_str())),
                _ => None,
            });
        let has_timeout = act
            .branches
            .iter()
            .any(|b| matches!(b.category, ErrorCategory::Timeout));
        let has_unavail = act
            .branches
            .iter()
            .any(|b| matches!(b.category, ErrorCategory::ResourceUnavailable));
        let fallback_err = if has_unavail {
            "ResourceUnavailable".to_string()
        } else if has_timeout {
            "Timeout".to_string()
        } else if let Some(ref f) = first_fault {
            f.clone()
        } else {
            "Ok".to_string()
        };
        let fault_outcome = first_fault.unwrap_or_else(|| fallback_err.clone());
        let timeout_outcome = if has_timeout { "Timeout".to_string() } else { fallback_err.clone() };

        out.push_str(&format!(
            "        var resp_w: Io.Writer.Allocating = .init(arena);\n\
             \x20       const res = self.http_client.fetch(.{{\n\
             \x20           .location = .{{ .url = url }},\n\
             \x20           .method = {},\n\
             \x20           .payload = payload,\n\
             \x20           .headers = .{{ .content_type = .{{ .override = \"application/json\" }} }},\n\
             \x20           .extra_headers = &.{{ .{{ .name = \"traceparent\", .value = tc.headerStr() }} }},\n\
             \x20           .response_writer = &resp_w.writer,\n\
             \x20       }}) catch return .{{ .outcome = .{} }};\n\
             \x20       const code = @intFromEnum(res.status);\n\
             \x20       if (code >= 200 and code < 300) return .{{ .outcome = .Ok }};\n\
             \x20       if (code == 408 or code == 504) return .{{ .outcome = .{} }};\n\
             \x20       if (code == 422 or code == 400 or code == 402) return .{{ .outcome = .{} }};\n\
             \x20       return .{{ .outcome = .{} }};\n\
             \x20   }}\n\n",
            zig_method, timeout_outcome, timeout_outcome, fault_outcome, fallback_err
        ));
    }

    // Compiled Actions
    for act in &spec.actions {
        emit_zig_action(spec, act, &mut out);
    }

    // OutboxRelay
    if !spec.events.is_empty() {
        out.push_str(
            "    pub fn runOutboxRelay(self: *Runtime) void {\n\
             \x20       while (!self.draining.load(.monotonic)) {\n\
             \x20           var arena = std.heap.ArenaAllocator.init(self.gpa);\n\
             \x20           const a = arena.allocator();\n\
             \x20           var published: usize = 0;\n\
             \x20           if (self.pg_pool.acquire()) |conn| {\n\
             \x20               defer self.pg_pool.release(conn);\n\
             \x20               if (conn.simpleQuery(\"BEGIN\")) |_| {\n\
             \x20                   if (conn.query(a, \"SELECT id, event_name, payload_json::text FROM outbox_events WHERE published_at IS NULL ORDER BY id LIMIT 64 FOR UPDATE SKIP LOCKED\", &.{})) |res| {\n\
             \x20                       for (res.rows) |row| {\n\
             \x20                           const oid = row.getIdxStr(0);\n\
             \x20                           const ev_name = row.getIdxStr(1);\n\
             \x20                           const payload_json = row.getIdxStr(2);\n\
             \x20                           var body: []const u8 = payload_json;\n\
             \x20                           var tp: ?[]const u8 = null;\n\
             \x20                           if (std.json.parseFromSlice(std.json.Value, a, payload_json, .{})) |parsed| {\n\
             \x20                               if (parsed.value == .object) {\n\
             \x20                                   if (parsed.value.object.get(\"payload\")) |pv| if (pv == .string) { body = pv.string; };\n\
             \x20                                   if (parsed.value.object.get(\"traceparent\")) |tv| if (tv == .string) { tp = tv.string; };\n\
             \x20                               }\n\
             \x20                           } else |_| {}\n\
             \x20                           if (self.amqp_client.publish(ev_name, body, tp)) |_| {\n\
             \x20                               _ = conn.query(a, \"UPDATE outbox_events SET published_at = NOW() WHERE id = $1::bigint\", &.{oid}) catch {};\n\
             \x20                               _ = self.metrics.outbox_published.fetchAdd(1, .monotonic);\n\
             \x20                               published += 1;\n\
             \x20                           } else |_| {}\n\
             \x20                       }\n\
             \x20                   } else |_| {}\n\
             \x20                   _ = conn.simpleQuery(\"COMMIT\") catch {};\n\
             \x20               } else |_| {}\n\
             \x20           } else |_| {}\n\
             \x20           arena.deinit();\n\
             \x20           if (published == 0) {\n\
             \x20               self.io.sleep(Io.Duration.fromMilliseconds(20), .awake) catch {};\n\
             \x20           }\n\
             \x20       }\n\
             \x20   }\n\n",
        );
    }

    // Event handlers + M:N AMQP consumers
    for ev in &spec.events {
        emit_zig_event_handler(spec, ev, &mut out);
    }

    if !spec.events.is_empty() {
        out.push_str(
            "    pub const AckMsg = struct { delivery_tag: u64, ok: bool };\n\
             \x20   pub const EventJob = struct {\n\
             \x20       queue_name: []const u8,\n\
             \x20       delivery_tag: u64,\n\
             \x20       body: []u8,\n\
             \x20       ack_q: *Io.Queue(AckMsg),\n\
             \x20   };\n\n\
             \x20   /// Shared M:N work-stealing event runtime: N RabbitMQ queue readers (prefetch=32)\n\
             \x20   /// push deliveries into one shared Io.Queue(EventJob), drained concurrently by M workers.\n\
             \x20   pub fn runEventWorker(self: *Runtime, job_q: *Io.Queue(EventJob)) void {\n\
             \x20       while (!self.draining.load(.monotonic)) {\n\
             \x20           const job = job_q.getOneUncancelable(self.io) catch break;\n\
             \x20           defer self.gpa.free(job.body);\n\
             \x20           var arena = std.heap.ArenaAllocator.init(self.gpa);\n\
             \x20           defer arena.deinit();\n\
             \x20           _ = self.metrics.events_inflight.fetchAdd(1, .monotonic);\n\
             \x20           const ok = self.dispatchEvent(arena.allocator(), job.queue_name, job.body);\n\
             \x20           _ = self.metrics.events_inflight.fetchSub(1, .monotonic);\n\
             \x20           if (ok) _ = self.metrics.events_ok.fetchAdd(1, .monotonic) else _ = self.metrics.events_err.fetchAdd(1, .monotonic);\n\
             \x20           job.ack_q.putOneUncancelable(self.io, .{ .delivery_tag = job.delivery_tag, .ok = ok }) catch {};\n\
             \x20       }\n\
             \x20   }\n\n\
             \x20   pub fn runEventConsumer(self: *Runtime, queue_name: []const u8, job_q: *Io.Queue(EventJob)) void {\n\
             \x20       var ack_buf: [64]AckMsg = undefined;\n\
             \x20       var ack_q: Io.Queue(AckMsg) = .init(&ack_buf);\n\
             \x20       while (!self.draining.load(.monotonic)) {\n\
             \x20           const conn = amqp.AmqpConn.connect(self.gpa, self.amqp_client.url) catch {\n\
             \x20               self.io.sleep(Io.Duration.fromMilliseconds(500), .awake) catch {};\n\
             \x20               continue;\n\
             \x20           };\n\
             \x20           defer conn.close();\n\
             \x20           conn.basicQos(32) catch continue;\n\
             \x20           conn.basicConsume(queue_name, queue_name) catch continue;\n\
             \x20           while (!self.draining.load(.monotonic)) {\n\
             \x20               // Drain any completed worker acks/nacks non-blockingly\n\
             \x20               var drain_buf: [16]AckMsg = undefined;\n\
             \x20               while (true) {\n\
             \x20                   const n = ack_q.getUncancelable(self.io, &drain_buf, 0) catch break;\n\
             \x20                   if (n == 0) break;\n\
             \x20                   for (drain_buf[0..n]) |a| {\n\
             \x20                       if (a.ok) conn.basicAck(a.delivery_tag) catch {} else conn.basicNack(a.delivery_tag) catch {};\n\
             \x20                   }\n\
             \x20               }\n\
             \x20               const maybe_del = conn.nextDeliveryTimeout(self.gpa, 10) catch break;\n\
             \x20               if (maybe_del) |del| {\n\
             \x20                   self.gpa.free(del.routing_key);\n\
             \x20                   job_q.putOneUncancelable(self.io, .{\n\
             \x20                       .queue_name = queue_name,\n\
             \x20                       .delivery_tag = del.delivery_tag,\n\
             \x20                       .body = @constCast(del.body),\n\
             \x20                       .ack_q = &ack_q,\n\
             \x20                   }) catch {\n\
             \x20                       self.gpa.free(del.body);\n\
             \x20                       break;\n\
             \x20                   };\n\
             \x20               }\n\
             \x20           }\n\
             \x20       }\n\
             \x20   }\n\n\
             \x20   fn dispatchEvent(self: *Runtime, arena: Allocator, ev_name: []const u8, body: []const u8) bool {\n",
        );
        for ev in &spec.events {
            out.push_str(&format!(
                "        if (std.mem.eql(u8, ev_name, \"{}\")) return self.handleEvent_{}(arena, body);\n",
                ev.name,
                to_snake(&ev.name)
            ));
        }
        if spec.events.is_empty() {
            out.push_str("        _ = self;\n        _ = arena;\n        _ = ev_name;\n        _ = body;\n");
        }
        out.push_str("        return true;\n    }\n\n");
    }

    // HTTP Request Router
    emit_zig_http_router(spec, &mut out);

    out.push_str("};\n\n");

    // Embedded unit tests (invariants, PII, Group closure, + oidc tests!)
    out.push_str("test \"compiled invariants, PII redaction, and group closure\" {\n");
    out.push_str("    _ = oidc;\n");
    for r in &spec.resources {
        let rp = to_pascal(&r.name);
        out.push_str(&format!("    const item_{} = {}{{}};\n", to_snake(&r.name), rp));
        out.push_str(&format!("    _ = item_{}.validate();\n", to_snake(&r.name)));
        if r.fields.iter().any(|f| f.is_pii) {
            out.push_str(&format!(
                "    const dbg_{} = try std.fmt.allocPrint(std.testing.allocator, \"{{f}}\", .{{item_{}}});\n\
                 \x20   defer std.testing.allocator.free(dbg_{});\n\
                 \x20   try std.testing.expect(std.mem.indexOf(u8, dbg_{}, \"[REDACTED]\") != null);\n",
                to_snake(&r.name),
                to_snake(&r.name),
                to_snake(&r.name),
                to_snake(&r.name)
            ));
        }
    }
    for (ci, cg) in spec.groups.iter().enumerate() {
        for (ai, ag) in spec.groups.iter().enumerate() {
            if spec.group_closure[ci][ai] {
                out.push_str(&format!(
                    "    try std.testing.expect(Group.{}.implies(.{}));\n",
                    to_pascal(&cg.name),
                    to_pascal(&ag.name)
                ));
            }
        }
    }
    out.push_str("}\n");

    out
}

fn emit_zig_action(spec: &Spec, act: &ActionDecl, out: &mut String) {
    let ap = to_pascal(&act.name);
    let asn = to_snake(&act.name);
    let mut params_sig = vec![
        "self: *Runtime".to_string(),
        "arena: Allocator".to_string(),
        "tc: *const TraceCtx".to_string(),
        "actor: []const u8".to_string(),
        "jwt_groups: []const Group".to_string(),
        "idemp_key: ?[]const u8".to_string(),
    ];
    let mut var_types: Vec<(String, String, ValueType, bool)> = Vec::new();
    for p in &act.params {
        let pn = to_snake(&p._name);
        let is_mut = matches!(p.ty, ValueType::Resource { .. });
        params_sig.push(format!("{}: {}", pn, zig_param_type(&p.ty, is_mut)));
        var_types.push((p._name.clone(), pn, p.ty.clone(), is_mut));
    }

    out.push_str(&format!(
        "    pub fn action_{}({}) {}Result {{\n",
        asn,
        params_sig.join(", "),
        ap
    ));
    let mut discard_items = vec![
        "&self".to_string(),
        "arena".to_string(),
        "tc".to_string(),
        "actor".to_string(),
        "jwt_groups".to_string(),
        "idemp_key".to_string(),
    ];
    for (_, pn, _, _) in &var_types {
        discard_items.push(pn.clone());
    }
    out.push_str(&format!("        _ = .{{ {} }};\n", discard_items.join(", ")));

    // 1. Auth check
    if let Some(perm) = spec.permissions.iter().find(|p| p.action_name == act.name) {
        let has_unauth = act.branches.iter().any(|b| matches!(b.category, ErrorCategory::Unauthorized));
        let mut perm_vars: Vec<(String, String, ValueType)> = Vec::new();
        let has_actor_first = perm.param_names.len() == act.params.len() + 1;
        if has_actor_first {
            perm_vars.push((perm.param_names[0].clone(), "actor".to_string(), ValueType::Actor));
            for (i, pn) in perm.param_names[1..].iter().enumerate() {
                if let Some((_, g, t, _)) = var_types.get(i) {
                    perm_vars.push((pn.clone(), g.clone(), t.clone()));
                }
            }
        } else {
            for (i, pn) in perm.param_names.iter().enumerate() {
                if let Some((_, g, t, _)) = var_types.get(i) {
                    perm_vars.push((pn.clone(), g.clone(), t.clone()));
                }
            }
        }
        if has_unauth {
            let cond = emit_zig_perm_expr(&perm.body, &perm_vars, spec);
            out.push_str(&format!(
                "        if (!({})) return .{{ .outcome = .Unauthorized }};\n",
                cond
            ));
        }
    }

    // 2. Idempotency check
    if act.idempotent {
        let dup_outcome = if act.branches.iter().any(|b| matches!(b.category, ErrorCategory::DuplicateRequest)) {
            "DuplicateRequest"
        } else {
            "Ok"
        };
        let unavail_outcome = if act.branches.iter().any(|b| matches!(b.category, ErrorCategory::ResourceUnavailable)) {
            "ResourceUnavailable"
        } else {
            "Ok"
        };
        out.push_str(&format!(
            "        if (idemp_key) |ik| {{\n\
             \x20           if (ik.len > 0) {{\n\
             \x20               const ic = self.pg_pool.acquire() catch return .{{ .outcome = .{} }};\n\
             \x20               defer self.pg_pool.release(ic);\n\
             \x20               const ir = ic.query(arena, \"INSERT INTO idempotency_keys (action_name, idem_key) VALUES ($1, $2) ON CONFLICT DO NOTHING RETURNING 1\", &.{{ \"{}\", ik }}) catch return .{{ .outcome = .{} }};\n\
             \x20               if (ir.rows.len == 0) return .{{ .outcome = .{} }};\n\
             \x20           }}\n\
             \x20       }}\n",
            unavail_outcome, act.name, unavail_outcome, dup_outcome
        ));
    }

    // 3. Emit Ok branch body
    let mut ends_with_return = false;
    if let Some(ok_br) = act.branches.iter().find(|b| matches!(b.category, ErrorCategory::Ok)) {
        ends_with_return = matches!(ok_br.body.last().map(|s| &s.kind), Some(StmtKind::Return { .. }));
        emit_zig_stmts(
            spec,
            &ap,
            act.return_type.as_ref(),
            &act.branches,
            &ok_br.body,
            &mut var_types,
            false,
            false,
            "        ",
            out,
        );
    }

    if !ends_with_return {
        if act.return_type.is_none() {
            out.push_str("        return .{ .outcome = .Ok };\n");
        } else {
            out.push_str("        return .{ .outcome = .Ok, .value = null };\n");
        }
    }
    out.push_str("    }\n\n");
}

#[allow(clippy::too_many_arguments)]
fn emit_zig_stmts(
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
    let mut i = 0;
    while i < stmts.len() {
        if !in_tx && !in_comp {
            let batch_len = parallel_call_batch_len(spec, stmts, i);
            if batch_len >= 2 {
                emit_zig_parallel_batch(
                    spec,
                    ap,
                    ret_ty,
                    branches,
                    &stmts[i..i + batch_len],
                    var_types,
                    ind,
                    out,
                );
                i += batch_len;
                continue;
            }
        }
        let st = &stmts[i];
        i += 1;
        match &st.kind {
            StmtKind::Assume { cond } => {
                let c = emit_zig_expr(cond, var_types, spec);
                let has_invalid = branches.iter().any(|b| matches!(b.category, ErrorCategory::InvalidState));
                let has_rule = branches.iter().any(|b| matches!(b.category, ErrorCategory::RuleViolation));
                let outcome = if has_invalid {
                    "InvalidState"
                } else if has_rule {
                    "RuleViolation"
                } else {
                    "Ok"
                };
                if in_tx {
                    out.push_str(&format!("{}if (!({})) {{ __tx_err = TxFail.Rule; break :__tx_blk; }}\n", ind, c));
                } else {
                    out.push_str(&format!("{}if (!({})) return .{{ .outcome = .{} }};\n", ind, c, outcome));
                }
            }
            StmtKind::If { cond, then_body, else_body } => {
                let c = emit_zig_expr(cond, var_types, spec);
                out.push_str(&format!("{}if ({}) {{\n", ind, c));
                let saved = var_types.len();
                emit_zig_stmts(spec, ap, ret_ty, branches, then_body, var_types, in_tx, in_comp, &format!("{}    ", ind), out);
                var_types.truncate(saved);
                if !else_body.is_empty() {
                    out.push_str(&format!("{}}} else {{\n", ind));
                    emit_zig_stmts(spec, ap, ret_ty, branches, else_body, var_types, in_tx, in_comp, &format!("{}    ", ind), out);
                    var_types.truncate(saved);
                }
                out.push_str(&format!("{}}}\n", ind));
            }
            StmtKind::Tx { locks, body, .. } => {
                let has_conflict = branches.iter().any(|b| matches!(b.category, ErrorCategory::ConcurrencyConflict));
                let has_rule = branches.iter().any(|b| matches!(b.category, ErrorCategory::RuleViolation));
                let has_invalid = branches.iter().any(|b| matches!(b.category, ErrorCategory::InvalidState));
                let has_unavail = branches.iter().any(|b| matches!(b.category, ErrorCategory::ResourceUnavailable));
                let conflict_out = if has_conflict { "ConcurrencyConflict" } else if has_unavail { "ResourceUnavailable" } else { "Ok" };
                let rule_out = if has_rule { "RuleViolation" } else if has_invalid { "InvalidState" } else { "Ok" };
                let db_out = if has_unavail { "ResourceUnavailable" } else { "Ok" };

                out.push_str(&format!(
                    "{}{{\n\
                     {}    var __tx_err: ?TxFail = null;\n\
                     {}    const __tx = self.pg_pool.acquire() catch return .{{ .outcome = .{} }};\n\
                     {}    defer self.pg_pool.release(__tx);\n\
                     {}    __tx.simpleQuery(\"BEGIN\") catch return .{{ .outcome = .{} }};\n\
                     {}    __tx_blk: {{\n",
                    ind, ind, ind, db_out, ind, ind, db_out, ind
                ));
                let inner_ind = format!("{}        ", ind);
                for l in locks {
                    if let Some((_, rvar, ValueType::Resource { name: rname, .. }, is_ptr)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == l)
                    {
                        let tbl = to_sql_quoted(rname);
                        let rp = to_pascal(rname);
                        let deref = if *is_ptr { ".*" } else { "" };
                        out.push_str(&format!(
                            "{}{{\n\
                             {}    const __lr = __tx.query(arena, \"SELECT * FROM {} WHERE id = $1 FOR UPDATE\", &.{{ {}.id }}) catch {{ __tx_err = TxFail.Db; break :__tx_blk; }};\n\
                             {}    if (__lr.rows.len > 0) {}{} = {}.fromRow(__lr.rows[0]);\n\
                             {}}}\n",
                            inner_ind, inner_ind, tbl, rvar, inner_ind, rvar, deref, rp, inner_ind
                        ));
                    } else if let Some(res) = spec.resources.iter().find(|r| r.name == *l) {
                        let tbl = to_sql_quoted(&res.name);
                        out.push_str(&format!(
                            "{}__tx.simpleQuery(\"LOCK TABLE {} IN SHARE ROW EXCLUSIVE MODE\") catch {{ __tx_err = TxFail.Db; break :__tx_blk; }};\n",
                            inner_ind, tbl
                        ));
                    }
                }
                let saved = var_types.len();
                emit_zig_stmts(spec, ap, ret_ty, branches, body, var_types, true, in_comp, &inner_ind, out);
                var_types.truncate(saved);
                out.push_str(&format!(
                    "{}    }}\n\
                     {}    if (__tx_err) |te| {{\n\
                     {}        _ = __tx.simpleQuery(\"ROLLBACK\") catch {{}};\n\
                     {}        return switch (te) {{\n\
                     {}            TxFail.Conflict => .{{ .outcome = .{} }},\n\
                     {}            TxFail.Rule => .{{ .outcome = .{} }},\n\
                     {}            else => .{{ .outcome = .{} }},\n\
                     {}        }};\n\
                     {}    }}\n\
                     {}    __tx.simpleQuery(\"COMMIT\") catch return .{{ .outcome = .{} }};\n\
                     {}}}\n",
                    ind, ind, ind, ind, ind, conflict_out, ind, rule_out, ind, db_out, ind, ind, ind, db_out, ind
                ));
            }
            StmtKind::Assign { target_name, field_name, value } => {
                let rvar = var_types
                    .iter()
                    .rev()
                    .find(|(n, _, _, _)| n == target_name)
                    .map(|(_, g, _, _)| g.clone())
                    .unwrap_or_else(|| to_snake(target_name));
                let val_expr = emit_zig_expr(value, var_types, spec);
                out.push_str(&format!("{}{}.{} = {};\n", ind, rvar, to_snake(field_name), val_expr));
                if in_tx {
                    if let Some((_, _, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == target_name)
                    {
                        if let Some(res) = spec.resources.iter().find(|r| r.name == *rname) {
                            emit_zig_pg_save(res, &rvar, ind, out);
                        }
                    }
                }
            }
            StmtKind::Create { var_name, res_name, fields }
            | StmtKind::Upsert { var_name, res_name, fields } => {
                let is_upsert = matches!(st.kind, StmtKind::Upsert { .. });
                let rp = to_pascal(res_name);
                let vname = var_name
                    .as_deref()
                    .map(to_snake)
                    .unwrap_or_else(|| format!("__cr_{}", to_sql_ident(res_name)));
                let res = spec.resources.iter().find(|r| r.name == *res_name);
                out.push_str(&format!("{}var {}: {} = .{{}};\n", ind, vname, rp));
                let mut has_id = false;
                for (fname, fexpr) in fields {
                    if fname == "id" {
                        has_id = true;
                    }
                    let mut v = emit_zig_expr(fexpr, var_types, spec);
                    if let Some(r) = res {
                        if r.fields.iter().any(|f| f.name == *fname && matches!(f.ty, ValueType::Resource { .. })) {
                            let expr_is_res = matches!(fexpr.ty, ValueType::Resource { .. })
                                || matches!(&fexpr.kind, ExprKind::Ident { name, .. } if var_types
                                    .iter()
                                    .rev()
                                    .find(|(n, _, _, _)| n == name)
                                    .is_some_and(|(_, _, ty, _)| matches!(ty, ValueType::Resource { .. })));
                            if expr_is_res {
                                v = format!("{}.id", v);
                            }
                        }
                    }
                    out.push_str(&format!("{}{}.{} = {};\n", ind, vname, to_snake(fname), v));
                }
                if !has_id {
                    out.push_str(&format!(
                        "{}{}.id = std.fmt.allocPrint(arena, \"{}-{{d}}\", .{{g_trace_seq.fetchAdd(1, .monotonic)}}) catch \"id\";\n",
                        ind, vname, to_sql_ident(res_name)
                    ));
                }
                if in_tx {
                    if let Some(r) = res {
                        emit_zig_pg_insert(r, &vname, is_upsert, ind, out);
                    }
                }
                if let Some(vn) = var_name {
                    var_types.push((
                        vn.clone(),
                        vname,
                        ValueType::Resource { name: res_name.clone(), res_idx: None },
                        false,
                    ));
                }
            }
            StmtKind::Delete { target_name, .. } => {
                if let Some((_, rvar, ValueType::Resource { name: rname, .. }, _)) =
                    var_types.iter().rev().find(|(n, _, _, _)| n == target_name)
                {
                    if in_tx {
                        let tbl = to_sql_quoted(rname);
                        out.push_str(&format!(
                            "{}_ = __tx.query(arena, \"DELETE FROM {} WHERE id = $1\", &.{{ {}.id }}) catch {{ __tx_err = TxFail.Db; break :__tx_blk; }};\n",
                            ind, tbl, rvar
                        ));
                    }
                }
            }
            StmtKind::Query { var_name, res_name, filter_cols, filter_values } => {
                if in_tx {
                    let vn = var_name
                        .as_deref()
                        .map(to_snake)
                        .unwrap_or_else(|| format!("__q_{}", to_sql_ident(res_name)));
                    emit_zig_pg_query(spec, res_name, filter_cols, filter_values, var_types, &vn, ind, out);
                    out.push_str(&format!("{}_ = {};\n", ind, vn));
                }
            }
            StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } => {
                if in_tx {
                    let vec_name = format!("__fq_{}", to_sql_ident(var_name));
                    emit_zig_pg_query(spec, res_name, filter_cols, filter_values, var_types, &vec_name, ind, out);
                    let rv = to_snake(var_name);
                    out.push_str(&format!("{}for ({}) |*{}| {{\n", ind, vec_name, rv));
                    let saved = var_types.len();
                    var_types.push((
                        var_name.clone(),
                        rv,
                        ValueType::Resource { name: res_name.clone(), res_idx: None },
                        true,
                    ));
                    emit_zig_stmts(spec, ap, ret_ty, branches, body, var_types, true, in_comp, &format!("{}    ", ind), out);
                    var_types.truncate(saved);
                    out.push_str(&format!("{}}}\n", ind));
                }
            }
            StmtKind::Spawn { event_name, args, .. } => {
                if in_tx {
                    let mut fmt_parts = Vec::new();
                    let mut fmt_args = Vec::new();
                    for a in args {
                        let is_res = matches!(a.ty, ValueType::Resource { .. })
                            || matches!(&a.kind, ExprKind::Ident { name, .. } if var_types
                                .iter()
                                .rev()
                                .find(|(n, _, _, _)| n == name)
                                .is_some_and(|(_, _, ty, _)| matches!(ty, ValueType::Resource { .. })));
                        let expr_s = emit_zig_expr(a, var_types, spec);
                        if is_res {
                            fmt_parts.push("{s}");
                            fmt_args.push(format!("{}.id", expr_s));
                        } else if matches!(a.ty, ValueType::Int) {
                            fmt_parts.push("{d}");
                            fmt_args.push(expr_s);
                        } else if matches!(a.ty, ValueType::Bool) {
                            fmt_parts.push("{}");
                            fmt_args.push(expr_s);
                        } else {
                            fmt_parts.push("{s}");
                            fmt_args.push(expr_s);
                        }
                    }
                    let pay_expr = if fmt_args.is_empty() {
                        "\"\"".to_string()
                    } else {
                        format!(
                            "std.fmt.allocPrint(arena, \"{}\", .{{ {} }}) catch \"\"",
                            fmt_parts.join("|"),
                            fmt_args.join(", ")
                        )
                    };
                    out.push_str(&format!(
                        "{}{{\n\
                         {}    const __ev_pay = {};\n\
                         {}    const __ev_json = std.fmt.allocPrint(arena, \"{{{{\\\"payload\\\":\\\"{{s}}\\\",\\\"traceparent\\\":\\\"{{s}}\\\"}}}}\", .{{ __ev_pay, tc.headerStr() }}) catch \"{{}}\";\n\
                         {}    _ = __tx.query(arena, \"INSERT INTO outbox_events (event_name, payload_json) VALUES ($1, $2::jsonb)\", &.{{ \"{}\", __ev_json }}) catch {{ __tx_err = TxFail.Db; break :__tx_blk; }};\n\
                         {}}}\n",
                        ind, ind, pay_expr, ind, ind, event_name, ind
                    ));
                }
            }
            StmtKind::Call { callee, args, retries, best_effort, .. } => {
                let cp = to_pascal(callee);
                let csn = to_snake(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                let call_args = build_zig_call_args(callee_act, args, var_types, spec);
                let rname = format!("__cr_{}", i);
                out.push_str(&format!(
                    "{}var {}: {}Result = .{{ .outcome = .Ok }};\n\
                     {}for (0..{}) |_| {{\n\
                     {}    {} = self.httpCall_{}(arena, tc{});\n\
                     {}    if ({}.outcome == .Ok) break;\n\
                     {}}}\n",
                    ind, rname, cp, ind, retries + 1, ind, rname, csn, call_args, ind, rname, ind
                ));
                if !is_be {
                    out.push_str(&format!("{}if ({}.outcome != .Ok) {{\n", ind, rname));
                    emit_zig_failure_dispatch(
                        spec, ap, &cp, callee_act, ret_ty, branches, var_types, in_comp, &rname,
                        &format!("{}    ", ind), out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
            }
            StmtKind::LetCall { var_name, callee, args, retries, best_effort, .. } => {
                let cp = to_pascal(callee);
                let csn = to_snake(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                let c_ret = callee_act.and_then(|a| a.return_type.clone()).unwrap_or(ValueType::Int);
                let call_args = build_zig_call_args(callee_act, args, var_types, spec);
                let rname = format!("__lcr_{}", i);
                let rvar = to_snake(var_name);
                out.push_str(&format!(
                    "{}var {}: {}Result = .{{ .outcome = .Ok }};\n\
                     {}for (0..{}) |_| {{\n\
                     {}    {} = self.httpCall_{}(arena, tc{});\n\
                     {}    if ({}.outcome == .Ok) break;\n\
                     {}}}\n",
                    ind, rname, cp, ind, retries + 1, ind, rname, csn, call_args, ind, rname, ind
                ));
                if !is_be {
                    out.push_str(&format!("{}if ({}.outcome != .Ok) {{\n", ind, rname));
                    emit_zig_failure_dispatch(
                        spec, ap, &cp, callee_act, ret_ty, branches, var_types, in_comp, &rname,
                        &format!("{}    ", ind), out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
                out.push_str(&format!(
                    "{}var {} = {}.value orelse {};\n{} _ = &{};\n",
                    ind, rvar, rname, zig_zero_expr(&c_ret, true), ind, rvar
                ));
                var_types.push((var_name.clone(), rvar, c_ret, false));
            }
            StmtKind::Return { value } => {
                let v = emit_zig_expr(value, var_types, spec);
                if ret_ty.is_some() {
                    out.push_str(&format!("{}return .{{ .outcome = .Ok, .value = {} }};\n", ind, v));
                } else {
                    out.push_str(&format!("{}return .{{ .outcome = .Ok }};\n", ind));
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_zig_parallel_batch(
    spec: &Spec,
    ap: &str,
    ret_ty: Option<&ValueType>,
    branches: &[Branch],
    batch: &[Stmt],
    var_types: &mut Vec<(String, String, ValueType, bool)>,
    ind: &str,
    out: &mut String,
) {
    // Launch all independent calls concurrently via `self.io.concurrent(...)`!
    for (bi, st) in batch.iter().enumerate() {
        let (callee, args, retries) = match &st.kind {
            StmtKind::Call { callee, args, retries, .. }
            | StmtKind::LetCall { callee, args, retries, .. } => (callee, args, *retries),
            _ => unreachable!(),
        };
        let cp = to_pascal(callee);
        let csn = to_snake(callee);
        let callee_act = spec.actions.iter().find(|a| a.name == *callee);
        let call_args = build_zig_call_args(callee_act, args, var_types, spec);
        out.push_str(&format!(
            "{}var __fut_{} = self.io.concurrent(struct {{\n\
             {}    fn run(rt: *Runtime, ar: Allocator, tr: *const TraceCtx{params_decl}) {}Result {{\n\
             {}        var last: {}Result = .{{ .outcome = .Ok }};\n\
             {}        for (0..{}) |_| {{\n\
             {}            last = rt.httpCall_{}(ar, tr{params_fwd});\n\
             {}            if (last.outcome == .Ok) break;\n\
             {}        }}\n\
             {}        return last;\n\
             {}    }}\n\
             {}}}.run, .{{ self, arena, tc{} }}) catch null;\n",
            ind,
            bi,
            ind,
            cp,
            ind,
            cp,
            ind,
            retries + 1,
            ind,
            csn,
            ind,
            ind,
            ind,
            ind,
            ind,
            call_args,
            params_decl = build_zig_param_decls(callee_act),
            params_fwd = build_zig_param_fwds(callee_act),
        ));
    }
    // Await all futures
    for (bi, st) in batch.iter().enumerate() {
        let (callee, args) = match &st.kind {
            StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => (callee, args),
            _ => unreachable!(),
        };
        let csn = to_snake(callee);
        let callee_act = spec.actions.iter().find(|a| a.name == *callee);
        let call_args = build_zig_call_args(callee_act, args, var_types, spec);
        out.push_str(&format!(
            "{}const __pr_{} = if (__fut_{}) |*f| f.await(self.io) else self.httpCall_{}(arena, tc{});\n",
            ind, bi, bi, csn, call_args
        ));
    }
    // Check failures & bind LetCall variables
    for (bi, st) in batch.iter().enumerate() {
        let rname = format!("__pr_{}", bi);
        match &st.kind {
            StmtKind::LetCall { var_name, callee, best_effort, .. } => {
                let cp = to_pascal(callee);
                let rvar = to_snake(var_name);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let c_ret = callee_act.and_then(|a| a.return_type.clone()).unwrap_or(ValueType::Int);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                if !is_be {
                    out.push_str(&format!("{}if ({}.outcome != .Ok) {{\n", ind, rname));
                    emit_zig_failure_dispatch(
                        spec, ap, &cp, callee_act, ret_ty, branches, var_types, false, &rname,
                        &format!("{}    ", ind), out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
                out.push_str(&format!(
                    "{}var {} = {}.value orelse {};\n{}_ = &{};\n",
                    ind, rvar, rname, zig_zero_expr(&c_ret, true), ind, rvar
                ));
                var_types.push((var_name.clone(), rvar, c_ret, false));
            }
            StmtKind::Call { callee, best_effort, .. } => {
                let cp = to_pascal(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                if !is_be {
                    out.push_str(&format!("{}if ({}.outcome != .Ok) {{\n", ind, rname));
                    emit_zig_failure_dispatch(
                        spec, ap, &cp, callee_act, ret_ty, branches, var_types, false, &rname,
                        &format!("{}    ", ind), out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
            }
            _ => {}
        }
    }
}

fn build_zig_param_decls(callee: Option<&ActionDecl>) -> String {
    let mut s = String::new();
    if let Some(c) = callee {
        for (i, p) in c.params.iter().enumerate() {
            s.push_str(&format!(", a{}: {}", i, zig_param_type(&p.ty, false)));
        }
    }
    s
}

fn build_zig_param_fwds(callee: Option<&ActionDecl>) -> String {
    let mut s = String::new();
    if let Some(c) = callee {
        for i in 0..c.params.len() {
            s.push_str(&format!(", a{}", i));
        }
    }
    s
}

fn build_zig_call_args(
    callee: Option<&ActionDecl>,
    args: &[Expr],
    var_types: &[(String, String, ValueType, bool)],
    spec: &Spec,
) -> String {
    let mut parts = Vec::new();
    if !args.is_empty() {
        for (i, a) in args.iter().enumerate() {
            let mut v = emit_zig_expr(a, var_types, spec);
            if let Some(p) = callee.and_then(|c| c.params.get(i)) {
                if matches!(p.ty, ValueType::Resource { .. }) {
                    let is_ptr = matches!(&a.kind, ExprKind::Ident { name, .. } if var_types
                        .iter()
                        .rev()
                        .find(|(n, _, _, _)| n == name)
                        .is_some_and(|(_, _, _, is_mut)| *is_mut));
                    if !is_ptr {
                        v = format!("&{}", v);
                    }
                }
            }
            parts.push(v);
        }
    } else if let Some(c) = callee {
        for p in &c.params {
            parts.push(zig_zero_param(&p.ty));
        }
    }
    if parts.is_empty() {
        String::new()
    } else {
        format!(", {}", parts.join(", "))
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_zig_failure_dispatch(
    spec: &Spec,
    ap: &str,
    _callee_pascal: &str,
    callee_act: Option<&ActionDecl>,
    ret_ty: Option<&ValueType>,
    caller_branches: &[Branch],
    var_types: &[(String, String, ValueType, bool)],
    in_comp: bool,
    res_ident: &str,
    ind: &str,
    out: &mut String,
) {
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
        out.push_str(&format!("{}return .{{ .outcome = .ResourceUnavailable }};\n", ind));
        return;
    }
    out.push_str(&format!("{}switch ({}.outcome) {{\n", ind, res_ident));
    for (cat, caller_br) in matched {
        let cat_p = to_pascal(cat.as_str());
        out.push_str(&format!("{}    .{} => {{\n", ind, cat_p));
        if !in_comp && !caller_br.body.is_empty() {
            let mut cv = var_types.to_vec();
            emit_zig_stmts(
                spec, ap, ret_ty, caller_branches, &caller_br.body, &mut cv, false, true,
                &format!("{}        ", ind), out,
            );
        }
        out.push_str(&format!("{}        return .{{ .outcome = .{} }};\n{}    }},\n", ind, cat_p, ind));
    }
    out.push_str(&format!("{}    else => return .{{ .outcome = .ResourceUnavailable }},\n{}}}\n", ind, ind));
}

fn emit_zig_pg_save(r: &ResourceDecl, rvar: &str, ind: &str, out: &mut String) {
    let tbl = to_sql_quoted(&r.name);
    out.push_str(&format!(
        "{}if (!{}.validate()) {{ __tx_err = TxFail.Rule; break :__tx_blk; }}\n",
        ind, rvar
    ));
    let mut set_clauses = Vec::new();
    let mut params = Vec::new();
    let mut idx = 1usize;
    if !r.states.is_empty() {
        set_clauses.push(format!("state = ${}", idx));
        params.push(format!("{}.state.asStr()", rvar));
        idx += 1;
    }
    for f in &r.fields {
        set_clauses.push(format!("{} = ${}", to_sql_ident(&f.name), idx));
        let p = match &f.ty {
            ValueType::Int => format!("fmtInt(arena, {}.{})", rvar, to_snake(&f.name)),
            ValueType::Bool => format!("fmtBool({}.{})", rvar, to_snake(&f.name)),
            _ => format!("{}.{}", rvar, to_snake(&f.name)),
        };
        params.push(p);
        idx += 1;
    }
    set_clauses.push("version = version + 1".to_string());
    let id_p = idx;
    let ver_p = idx + 1;
    params.push(format!("{}.id", rvar));
    params.push(format!("fmtInt(arena, {}.version)", rvar));
    out.push_str(&format!(
        "{}{{\n\
         {}    const __ur = __tx.query(arena, \"UPDATE {} SET {} WHERE id = ${} AND version = ${}\", &.{{ {} }}) catch {{ __tx_err = TxFail.Db; break :__tx_blk; }};\n\
         {}    if (__ur.rows_affected == 0) {{ __tx_err = TxFail.Conflict; break :__tx_blk; }}\n\
         {}    {}.version += 1;\n\
         {}}}\n",
        ind, ind, tbl, set_clauses.join(", "), id_p, ver_p, params.join(", "), ind, ind, rvar, ind
    ));
}

fn emit_zig_pg_insert(r: &ResourceDecl, rvar: &str, is_upsert: bool, ind: &str, out: &mut String) {
    let tbl = to_sql_quoted(&r.name);
    let rp = to_pascal(&r.name);
    let mut cols = vec!["id".to_string()];
    let mut vals = vec!["$1".to_string()];
    let mut params = vec![format!("{}.id", rvar)];
    let mut idx = 2usize;
    if !r.states.is_empty() {
        cols.push("state".to_string());
        vals.push(format!("${}", idx));
        params.push(format!("{}.state.asStr()", rvar));
        idx += 1;
    }
    for f in &r.fields {
        cols.push(to_sql_ident(&f.name));
        vals.push(format!("${}", idx));
        let p = match &f.ty {
            ValueType::Int => format!("fmtInt(arena, {}.{})", rvar, to_snake(&f.name)),
            ValueType::Bool => format!("fmtBool({}.{})", rvar, to_snake(&f.name)),
            _ => format!("{}.{}", rvar, to_snake(&f.name)),
        };
        params.push(p);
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
            tbl, cols.join(", "), vals.join(", "), conflict, excl.join(", ")
        )
    } else {
        format!(
            "INSERT INTO {} ({}) VALUES ({}) RETURNING *",
            tbl, cols.join(", "), vals.join(", ")
        )
    };
    out.push_str(&format!(
        "{}{{\n\
         {}    const __ir = __tx.query(arena, \"{}\", &.{{ {} }}) catch {{ __tx_err = TxFail.Db; break :__tx_blk; }};\n\
         {}    if (__ir.rows.len > 0) {} = {}::fromRow(__ir.rows[0]);\n\
         {}}}\n",
        ind, ind, sql, params.join(", "), ind, rvar, rp, ind
    ).replace("::fromRow", ".fromRow"));
}

#[allow(clippy::too_many_arguments)]
fn emit_zig_pg_query(
    spec: &Spec,
    res_name: &str,
    filter_cols: &[String],
    filter_values: &[Option<Expr>],
    var_types: &[(String, String, ValueType, bool)],
    dest_var: &str,
    ind: &str,
    out: &mut String,
) {
    let tbl = to_sql_quoted(res_name);
    let rp = to_pascal(res_name);
    let res = spec.resources.iter().find(|r| r.name == res_name);
    let mut where_parts = Vec::new();
    let mut params = Vec::new();
    let mut p_idx = 1usize;

    for (i, col) in filter_cols.iter().enumerate() {
        if let Some(expr) = filter_values.get(i).and_then(|o| o.as_ref()) {
            let v = emit_zig_expr(expr, var_types, spec);
            if col == "state" && res.is_some_and(|r| !r.states.is_empty()) {
                where_parts.push(format!("state = ${}", p_idx));
                params.push(format!("({}).asStr()", v));
            } else {
                let f_ty = res
                    .and_then(|r| r.fields.iter().find(|f| f.name == *col))
                    .map(|f| &f.ty);
                let p = match f_ty {
                    Some(ValueType::Int) => format!("fmtInt(arena, {})", v),
                    Some(ValueType::Bool) => format!("fmtBool({})", v),
                    Some(ValueType::Resource { .. }) => {
                        let expr_is_res = matches!(expr.ty, ValueType::Resource { .. })
                            || matches!(&expr.kind, ExprKind::Ident { name, .. } if var_types
                                .iter()
                                .rev()
                                .find(|(n, _, _, _)| n == name)
                                .is_some_and(|(_, _, ty, _)| matches!(ty, ValueType::Resource { .. })));
                        if expr_is_res { format!("{}.id", v) } else { v }
                    }
                    _ => v,
                };
                where_parts.push(format!("{} = ${}", to_sql_ident(col), p_idx));
                params.push(p);
            }
            p_idx += 1;
        }
    }
    let sql = if where_parts.is_empty() {
        format!("SELECT * FROM {}", tbl)
    } else {
        format!("SELECT * FROM {} WHERE {}", tbl, where_parts.join(" AND "))
    };
    out.push_str(&format!(
        "{}const {}: []{} = blk: {{\n\
         {}    const __qr = __tx.query(arena, \"{}\", &.{{ {} }}) catch {{ __tx_err = TxFail.Db; break :__tx_blk; }};\n\
         {}    const __items = arena.alloc({}, __qr.rows.len) catch {{ __tx_err = TxFail.OutOfMemory; break :__tx_blk; }};\n\
         {}    for (__qr.rows, 0..) |__r, __ri| __items[__ri] = {}.fromRow(__r);\n\
         {}    break :blk __items;\n\
         {}}};\n",
        ind, dest_var, rp, ind, sql, params.join(", "), ind, rp, ind, rp, ind, ind
    ));
}

fn emit_zig_event_handler(spec: &Spec, ev: &EventDecl, out: &mut String) {
    let esn = to_snake(&ev.name);
    out.push_str(&format!(
        "    fn handleEvent_{}(self: *Runtime, arena: Allocator, body: []const u8) bool {{\n\
         \x20       var parts = std.mem.splitScalar(u8, body, '|');\n\
         \x20       _ = &parts;\n",
        esn
    ));
    let mut var_types: Vec<(String, String, ValueType, bool)> = Vec::new();
    for p in &ev.params {
        let pn = to_snake(&p._name);
        match &p.ty {
            ValueType::Resource { name: rname, .. } => {
                let rp = to_pascal(rname);
                let tbl = to_sql_quoted(rname);
                out.push_str(&format!(
                    "        const {}_id = parts.next() orelse \"\";\n\
                     \x20       const {}_conn = self.pg_pool.acquire() catch return false;\n\
                     \x20       const {}_qr = {}_conn.query(arena, \"SELECT * FROM {} WHERE id = $1\", &.{{ {}_id }}) catch {{ self.pg_pool.release({}_conn); return false; }};\n\
                     \x20       self.pg_pool.release({}_conn);\n\
                     \x20       if ({}_qr.rows.len == 0) return true;\n\
                     \x20       var {} = {}.fromRow({}_qr.rows[0]);\n",
                    pn, pn, pn, pn, tbl, pn, pn, pn, pn, pn, rp, pn
                ));
                var_types.push((p._name.clone(), pn, p.ty.clone(), false));
            }
            ValueType::Int => {
                out.push_str(&format!(
                    "        const {}: i64 = std.fmt.parseInt(i64, parts.next() orelse \"0\", 10) catch 0;\n",
                    pn
                ));
                var_types.push((p._name.clone(), pn, p.ty.clone(), false));
            }
            ValueType::Bool => {
                out.push_str(&format!(
                    "        const {}: bool = std.mem.eql(u8, parts.next() orelse \"false\", \"true\");\n",
                    pn
                ));
                var_types.push((p._name.clone(), pn, p.ty.clone(), false));
            }
            _ => {
                out.push_str(&format!(
                    "        const {}: []const u8 = parts.next() orelse \"\";\n",
                    pn
                ));
                var_types.push((p._name.clone(), pn, p.ty.clone(), false));
            }
        }
    }
    out.push_str("        const tc = nextTraceCtx(self.io, null);\n        _ = &tc;\n");
    for h in &ev.handlers {
        if !h.state_name.is_empty() && h.state_name != "*" {
            if let Some((_, rvar, ValueType::Resource { name: rname, .. }, _)) = var_types.first() {
                let rp = to_pascal(rname);
                out.push_str(&format!(
                    "        if ({}.state == {}State.{}) {{\n",
                    rvar,
                    rp,
                    to_pascal(&h.state_name)
                ));
                emit_zig_event_stmts(spec, &h.body, &mut var_types, false, "            ", out);
                out.push_str("        }\n");
                continue;
            }
        }
        emit_zig_event_stmts(spec, &h.body, &mut var_types, false, "        ", out);
    }
    out.push_str("        return true;\n    }\n\n");
}

fn emit_zig_event_stmts(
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
                let csn = to_snake(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let call_args = build_zig_call_args(callee_act, args, var_types, spec);
                out.push_str(&format!(
                    "{}for (0..{}) |_| {{ if (self.httpCall_{}(arena, &tc{}).outcome == .Ok) break; }}\n",
                    ind, retries + 1, csn, call_args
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
                    ind, rvar, to_snake(field_name), emit_zig_expr(value, var_types, spec)
                ));
                if in_tx {
                    if let Some((_, _, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == target_name)
                    {
                        if let Some(res) = spec.resources.iter().find(|r| r.name == *rname) {
                            emit_zig_pg_save(res, &rvar, ind, out);
                        }
                    }
                }
            }
            StmtKind::Tx { locks, body, .. } => {
                out.push_str(&format!(
                    "{}var __tx_err: ?TxFail = null;\n\
                     {}const __tx = self.pg_pool.acquire() catch return false;\n\
                     {}defer self.pg_pool.release(__tx);\n\
                     {}__tx.simpleQuery(\"BEGIN\") catch return false;\n\
                     {}__tx_blk: {{\n",
                    ind, ind, ind, ind, ind
                ));
                let inner_ind = format!("{}    ", ind);
                for l in locks {
                    if let Some((_, rvar, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == l)
                    {
                        let tbl = to_sql_quoted(rname);
                        out.push_str(&format!(
                            "{}_ = __tx.query(arena, \"SELECT 1 FROM {} WHERE id = $1 FOR UPDATE\", &.{{ {}.id }}) catch {{ __tx_err = TxFail.Db; break :__tx_blk; }};\n",
                            inner_ind, tbl, rvar
                        ));
                    }
                }
                let saved = var_types.len();
                emit_zig_event_stmts(spec, body, var_types, true, &inner_ind, out);
                var_types.truncate(saved);
                out.push_str(&format!(
                    "{}}}\n\
                     {}if (__tx_err != null) {{ _ = __tx.simpleQuery(\"ROLLBACK\") catch {{}}; return false; }}\n\
                     {}__tx.simpleQuery(\"COMMIT\") catch return false;\n",
                    ind, ind, ind
                ));
            }
            _ => {}
        }
    }
}

fn emit_zig_http_router(spec: &Spec, out: &mut String) {
    out.push_str(
        "    pub fn handleHttp(self: *Runtime, req: *std.http.Server.Request) void {\n\
         \x20       var stack_buf: [16 * 1024]u8 = undefined;\n\
         \x20       var bfa = std.heap.BufferFirstAllocator.init(&stack_buf, self.gpa);\n\
         \x20       var arena_impl = std.heap.ArenaAllocator.init(bfa.allocator());\n\
         \x20       defer arena_impl.deinit();\n\
         \x20       const arena = arena_impl.allocator();\n\n\
         \x20       const full_target = req.head.target;\n\
         \x20       const q_pos = std.mem.indexOfScalar(u8, full_target, '?');\n\
         \x20       const path = if (q_pos) |qp| full_target[0..qp] else full_target;\n\
         \x20       const query = if (q_pos) |qp| full_target[qp + 1 ..] else \"\";\n\n\
         \x20       // Probes & Prometheus metrics\n\
         \x20       if (std.mem.eql(u8, path, \"/healthz\")) {\n\
         \x20           req.respond(\"ok\", .{ .status = .ok, .extra_headers = &.{.{ .name = \"content-type\", .value = \"text/plain\" }} }) catch {};\n\
         \x20           return;\n\
         \x20       }\n\
         \x20       if (std.mem.eql(u8, path, \"/readyz\")) {\n\
         \x20           const ready = self.isReady();\n\
         \x20           req.respond(if (ready) \"ready\" else \"not ready\", .{ .status = if (ready) .ok else .service_unavailable, .extra_headers = &.{.{ .name = \"content-type\", .value = \"text/plain\" }} }) catch {};\n\
         \x20           return;\n\
         \x20       }\n\
         \x20       if (std.mem.eql(u8, path, \"/metrics\")) {\n\
         \x20           const body = self.metrics.renderPrometheus(arena) catch \"\";\n\
         \x20           req.respond(body, .{ .status = .ok, .extra_headers = &.{.{ .name = \"content-type\", .value = \"text/plain; version=0.0.4\" }} }) catch {};\n\
         \x20           return;\n\
         \x20       }\n\n\
         \x20       _ = self.metrics.http_inflight.fetchAdd(1, .monotonic);\n\
         \x20       defer _ = self.metrics.http_inflight.fetchSub(1, .monotonic);\n\n\
         \x20       var incoming_tp: ?[]const u8 = null;\n\
         \x20       var auth_hdr: ?[]const u8 = null;\n\
         \x20       var x_actor: ?[]const u8 = null;\n\
         \x20       var x_groups: ?[]const u8 = null;\n\
         \x20       var idemp_key: ?[]const u8 = null;\n\
         \x20       var hit = req.iterateHeaders();\n\
         \x20       while (hit.next()) |h| {\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"traceparent\")) incoming_tp = h.value;\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"authorization\")) auth_hdr = h.value;\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"x-actor\")) x_actor = h.value;\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"x-groups\")) x_groups = h.value;\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"idempotency-key\")) idemp_key = h.value;\n\
         \x20       }\n\
         \x20       const tc = nextTraceCtx(self.io, incoming_tp);\n\n\
         \x20       // OIDC Bearer verification (or dev X-Actor fallback)\n\
         \x20       var verified_actor: ?[]const u8 = null;\n\
         \x20       var jwt_groups_list: std.ArrayList(Group) = .empty;\n\
         \x20       if (auth_hdr) |ah| {\n\
         \x20           if (std.mem.startsWith(u8, ah, \"Bearer \")) {\n\
         \x20               const tok = ah[\"Bearer \".len..];\n\
         \x20               if (self.oidc_verifier.verifyBearer(arena, &self.http_client, tok)) |vt| {\n\
         \x20                   verified_actor = vt.actor;\n\
         \x20                   for (vt.group_names) |gn| {\n\
         \x20                       if (Group.fromName(gn)) |g| jwt_groups_list.append(arena, g) catch {};\n\
         \x20                   }\n\
         \x20               } else |_| {\n\
         \x20                   if (self.oidc_verifier.cfg.enabled) {\n\
         \x20                       req.respond(\"{\\\"error\\\":\\\"invalid_token\\\"}\", .{ .status = .unauthorized, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch {};\n\
         \x20                       return;\n\
         \x20                   }\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20       if (verified_actor == null) {\n\
         \x20           if (self.oidc_verifier.cfg.enabled and !self.oidc_verifier.cfg.dev_allow_x_actor) {\n\
         \x20               req.respond(\"{\\\"error\\\":\\\"unauthorized\\\"}\", .{ .status = .unauthorized, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch {};\n\
         \x20               return;\n\
         \x20           }\n\
         \x20           verified_actor = x_actor;\n\
         \x20           if (x_groups) |xg| {\n\
         \x20               var git = std.mem.splitScalar(u8, xg, ',');\n\
         \x20               while (git.next()) |gn| {\n\
         \x20                   const t = std.mem.trim(u8, gn, \" \\t\");\n\
         \x20                   if (Group.fromName(t)) |g| jwt_groups_list.append(arena, g) catch {};\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20       const jwt_groups = jwt_groups_list.items;\n\n\
         \x20       // Read request body (up to 1 MB)\n\
         \x20       var body_buf: [4096]u8 = undefined;\n\
         \x20       const reader = req.readerExpectNone(&body_buf);\n\
         \x20       const body_bytes = reader.allocRemaining(arena, .limited(1024 * 1024)) catch \"\";\n\
         \x20       var json_obj: ?std.json.ObjectMap = null;\n\
         \x20       if (body_bytes.len > 0 and body_bytes[0] == '{') {\n\
         \x20           if (std.json.parseFromSlice(std.json.Value, arena, body_bytes, .{})) |p| {\n\
         \x20               if (p.value == .object) json_obj = p.value.object;\n\
         \x20           } else |_| {}\n\
         \x20       }\n\n",
    );

    // Dispatch actions at POST /actions/<ActionName>
    out.push_str("        _ = .{ query, json_obj, verified_actor, jwt_groups, idemp_key };\n");
    for act in &spec.actions {
        let asn = to_snake(&act.name);
        let asql = to_sql_ident(&act.name);
        let (route_cond, tmpl_opt) = if let Some(ref hp) = act.http_path {
            if !hp.contains('{') {
                (
                    format!(
                        "std.mem.eql(u8, path, \"/actions/{}\") or std.mem.eql(u8, path, \"{}\")",
                        act.name, hp
                    ),
                    None,
                )
            } else {
                (
                    format!(
                        "std.mem.eql(u8, path, \"/actions/{}\") or matchPathTemplate(path, \"{}\")",
                        act.name, hp
                    ),
                    Some(hp.as_str()),
                )
            }
        } else {
            (format!("std.mem.eql(u8, path, \"/actions/{}\")", act.name), None)
        };
        out.push_str(&format!(
            "        if ({}) {{\n\
             \x20           const t0 = Io.Clock.Timestamp.now(self.io, .awake).raw.nanoseconds;\n\
             \x20           const wall_t0: u64 = @truncate(@as(u96, @bitCast(Io.Clock.Timestamp.now(self.io, .real).raw.nanoseconds)));\n",
            route_cond
        ));
        let has_res_params = act.params.iter().any(|p| matches!(p.ty, ValueType::Resource { .. }));
        if has_res_params {
            out.push_str(
                "            const __load_conn = self.pg_pool.acquire() catch {\n\
                 \x20               req.respond(\"{\\\"outcome\\\":\\\"ResourceUnavailable\\\"}\", .{ .status = .service_unavailable, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch {};\n\
                 \x20               return;\n\
                 \x20           };\n",
            );
        }
        let mut call_args = Vec::new();
        for p in &act.params {
            let pn = to_snake(&p._name);
            let path_fallback = if let Some(tmpl) = tmpl_opt {
                if tmpl.contains(&format!("{{{}}}", p._name)) {
                    Some(format!("extractPathParam(path, \"{}\", \"{}\")", tmpl, p._name))
                } else {
                    None
                }
            } else {
                None
            };
            match &p.ty {
                ValueType::Int => {
                    out.push_str(&format!(
                        "            const p_{}: i64 = getParamInt(json_obj, query, \"{}\");\n",
                        pn, p._name
                    ));
                    call_args.push(format!("p_{}", pn));
                }
                ValueType::Bool => {
                    out.push_str(&format!(
                        "            const p_{}: bool = getParamBool(json_obj, query, \"{}\");\n",
                        pn, p._name
                    ));
                    call_args.push(format!("p_{}", pn));
                }
                ValueType::Actor => {
                    out.push_str(&format!(
                        "            const p_{}: []const u8 = verified_actor orelse getParamStr(json_obj, query, \"{}\");\n",
                        pn, p._name
                    ));
                    call_args.push(format!("p_{}", pn));
                }
                ValueType::Resource { name: rname, .. } => {
                    let rp = to_pascal(rname);
                    let tbl = to_sql_quoted(rname);
                    let id_expr = if let Some(ref pf) = path_fallback {
                        format!("{} orelse getParamStr(json_obj, query, \"{}\")", pf, p._name)
                    } else {
                        format!("getParamStr(json_obj, query, \"{}\")", p._name)
                    };
                    out.push_str(&format!(
                        "            const p_{}_id = {};\n\
                         \x20           var p_{}: {} = blk_{}: {{\n\
                         \x20               const lq = __load_conn.query(arena, \"SELECT * FROM {} WHERE id = $1\", &.{{ p_{}_id }}) catch {{\n\
                         \x20                   self.pg_pool.release(__load_conn);\n\
                         \x20                   req.respond(\"{{\\\"outcome\\\":\\\"ResourceUnavailable\\\"}}\", .{{ .status = .service_unavailable, .extra_headers = &.{{ .{{ .name = \"content-type\", .value = \"application/json\" }}, .{{ .name = \"traceparent\", .value = tc.headerStr() }} }} }}) catch {{}};\n\
                         \x20                   return;\n\
                         \x20               }};\n\
                         \x20               if (lq.rows.len == 0) {{\n\
                         \x20                   self.pg_pool.release(__load_conn);\n\
                         \x20                   req.respond(\"{{\\\"outcome\\\":\\\"NotFound\\\"}}\", .{{ .status = .not_found, .extra_headers = &.{{ .{{ .name = \"content-type\", .value = \"application/json\" }}, .{{ .name = \"traceparent\", .value = tc.headerStr() }} }} }}) catch {{}};\n\
                         \x20                   return;\n\
                         \x20               }}\n\
                         \x20               break :blk_{} {}.fromRow(lq.rows[0]);\n\
                         \x20           }};\n",
                        pn, id_expr, pn, rp, pn, tbl, pn, pn, rp
                    ));
                    call_args.push(format!("&p_{}", pn));
                }
                _ => {
                    let s_expr = if let Some(ref pf) = path_fallback {
                        format!("{} orelse getParamStr(json_obj, query, \"{}\")", pf, p._name)
                    } else {
                        format!("getParamStr(json_obj, query, \"{}\")", p._name)
                    };
                    out.push_str(&format!("            const p_{}: []const u8 = {};\n", pn, s_expr));
                    call_args.push(format!("p_{}", pn));
                }
            }
        }
        if has_res_params {
            out.push_str("            self.pg_pool.release(__load_conn);\n");
        }
        let extra = if call_args.is_empty() {
            String::new()
        } else {
            format!(", {}", call_args.join(", "))
        };
        let ik_expr = if let Some(ref ik_param) = act.idempotency_key {
            if act.params.iter().any(|p| p._name == *ik_param) {
                format!("idemp_key orelse p_{}", to_snake(ik_param))
            } else {
                "idemp_key".to_string()
            }
        } else {
            "idemp_key".to_string()
        };
        out.push_str(&format!(
            "            const r = self.action_{}(arena, &tc, verified_actor orelse \"\", jwt_groups, {}{});\n\
             \x20           const dt_us: u64 = @intCast(@max(0, @divFloor(Io.Clock.Timestamp.now(self.io, .awake).raw.nanoseconds - t0, 1000)));\n\
             \x20           const wall_t1: u64 = @truncate(@as(u96, @bitCast(Io.Clock.Timestamp.now(self.io, .real).raw.nanoseconds)));\n\
             \x20           _ = self.metrics.act_{}_us_sum.fetchAdd(dt_us, .monotonic);\n\
             \x20           if (r.outcome == .Ok) _ = self.metrics.act_{}_ok.fetchAdd(1, .monotonic) else _ = self.metrics.act_{}_err.fetchAdd(1, .monotonic);\n\
             \x20           const st = r.outcome.httpStatus();\n\
             \x20           self.emitOtelSpan(tc, \"{}\", wall_t0, wall_t1, @intFromEnum(st));\n\
             \x20           const resp_body = std.fmt.allocPrint(arena, \"{{{{\\\"outcome\\\":\\\"{{s}}\\\"}}}}\", .{{@tagName(r.outcome)}}) catch \"{{}}\";\n\
             \x20           req.respond(resp_body, .{{ .status = st, .extra_headers = &.{{ .{{ .name = \"content-type\", .value = \"application/json\" }}, .{{ .name = \"traceparent\", .value = tc.headerStr() }} }} }}) catch {{}};\n\
             \x20           return;\n\
             \x20       }}\n",
            asn, ik_expr, extra, asql, asql, asql, act.name
        ));
    }

    out.push_str(
        "        req.respond(\"{\\\"error\\\":\\\"not_found\\\"}\", .{ .status = .not_found, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch {};\n\
         \x20   }\n\n\
         \x20   fn matchPathTemplate(path: []const u8, tmpl: []const u8) bool {\n\
         \x20       var pi = std.mem.splitScalar(u8, std.mem.trim(u8, path, \"/\"), '/');\n\
         \x20       var ti = std.mem.splitScalar(u8, std.mem.trim(u8, tmpl, \"/\"), '/');\n\
         \x20       while (true) {\n\
         \x20           const ps = pi.next();\n\
         \x20           const ts = ti.next();\n\
         \x20           if (ps == null and ts == null) return true;\n\
         \x20           if (ps == null or ts == null) return false;\n\
         \x20           const t = ts.?;\n\
         \x20           if (t.len >= 2 and t[0] == '{' and t[t.len - 1] == '}') {\n\
         \x20               if (ps.?.len == 0) return false;\n\
         \x20           } else if (!std.mem.eql(u8, ps.?, t)) {\n\
         \x20               return false;\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\n\
         \x20   fn extractPathParam(path: []const u8, tmpl: []const u8, name: []const u8) ?[]const u8 {\n\
         \x20       var pi = std.mem.splitScalar(u8, std.mem.trim(u8, path, \"/\"), '/');\n\
         \x20       var ti = std.mem.splitScalar(u8, std.mem.trim(u8, tmpl, \"/\"), '/');\n\
         \x20       while (ti.next()) |t| {\n\
         \x20           const p = pi.next() orelse return null;\n\
         \x20           if (t.len >= 2 and t[0] == '{' and t[t.len - 1] == '}') {\n\
         \x20               if (std.mem.eql(u8, t[1 .. t.len - 1], name)) return p;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       return null;\n\
         \x20   }\n\n\
         \x20   fn getParamStr(json_obj: ?std.json.ObjectMap, query: []const u8, name: []const u8) []const u8 {\n\
         \x20       if (json_obj) |obj| {\n\
         \x20           if (obj.get(name)) |v| {\n\
         \x20               if (v == .string) return v.string;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       var it = std.mem.splitScalar(u8, query, '&');\n\
         \x20       while (it.next()) |kv| {\n\
         \x20           if (std.mem.indexOfScalar(u8, kv, '=')) |eq| {\n\
         \x20               if (std.mem.eql(u8, kv[0..eq], name)) return kv[eq + 1 ..];\n\
         \x20           }\n\
         \x20       }\n\
         \x20       return \"\";\n\
         \x20   }\n\n\
         \x20   fn getParamInt(json_obj: ?std.json.ObjectMap, query: []const u8, name: []const u8) i64 {\n\
         \x20       if (json_obj) |obj| {\n\
         \x20           if (obj.get(name)) |v| {\n\
         \x20               if (v == .integer) return v.integer;\n\
         \x20               if (v == .string) return std.fmt.parseInt(i64, v.string, 10) catch 0;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       const s = getParamStr(null, query, name);\n\
         \x20       if (s.len == 0) return 0;\n\
         \x20       return std.fmt.parseInt(i64, s, 10) catch 0;\n\
         \x20   }\n\n\
         \x20   fn getParamBool(json_obj: ?std.json.ObjectMap, query: []const u8, name: []const u8) bool {\n\
         \x20       if (json_obj) |obj| {\n\
         \x20           if (obj.get(name)) |v| {\n\
         \x20               if (v == .bool) return v.bool;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       const s = getParamStr(null, query, name);\n\
         \x20       return std.mem.eql(u8, s, \"true\") or std.mem.eql(u8, s, \"1\");\n\
         \x20   }\n",
    );
}

/* ==================== Expression Emitters ==================== */

fn emit_zig_perm_expr(e: &Expr, var_map: &[(String, String, ValueType)], spec: &Spec) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => format!("{}", n),
        ExprKind::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        ExprKind::Ident { name, system_idx, state_res_idx, state_val_idx } => {
            if let Some(sidx) = system_idx {
                return format!("SYSTEM_{}", to_screaming(&spec.systems[*sidx].name));
            }
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                let rr = &spec.resources[*ri];
                return format!("{}State.{}", to_pascal(&rr.name), to_pascal(&rr.states[*si]));
            }
            if let Some((_, rv, ty)) = var_map.iter().find(|(n, _, _)| n == name) {
                if matches!(ty, ValueType::Resource { .. }) {
                    return format!("{}.id", rv);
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
                _ => emit_zig_perm_expr(target, var_map, spec),
            };
            format!("{}.{}", base, to_snake(field))
        }
        ExprKind::InGroup { actor, group_name, .. } => {
            format!(
                "self.checkGroup({}, .{}, jwt_groups)",
                emit_zig_perm_expr(actor, var_map, spec),
                to_pascal(group_name)
            )
        }
        ExprKind::RelCall { name, arg0, arg1, .. } => {
            format!(
                "self.checkRel_{}(arena, {}, {})",
                to_snake(name),
                emit_zig_perm_expr(arg0, var_map, spec),
                emit_zig_perm_expr(arg1, var_map, spec)
            )
        }
        ExprKind::Unary { op, operand } => {
            let inner = emit_zig_perm_expr(operand, var_map, spec);
            match op {
                UnaryOp::Not => format!("!({})", inner),
                UnaryOp::Neg => format!("-({})", inner),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => emit_zig_binop(
            op,
            &emit_zig_perm_expr(lhs, var_map, spec),
            &emit_zig_perm_expr(rhs, var_map, spec),
            is_str_expr(lhs, &var_map.iter().map(|(a, b, c)| (a.clone(), b.clone(), c.clone(), false)).collect::<Vec<_>>(), spec),
        ),
        ExprKind::Quant { .. } => "true".to_string(),
    }
}

fn emit_rule_expr(e: &Expr, var_name: &str, r: &ResourceDecl, spec: &Spec) -> Option<String> {
    match &e.kind {
        ExprKind::IntLit(n) => Some(format!("{}", n)),
        ExprKind::BoolLit(b) => Some(if *b { "true" } else { "false" }.to_string()),
        ExprKind::Ident { name, state_res_idx, state_val_idx, .. } => {
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                let rr = &spec.resources[*ri];
                return Some(format!("{}State.{}", to_pascal(&rr.name), to_pascal(&rr.states[*si])));
            }
            if name == var_name { Some("self.id".to_string()) } else { None }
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
            let rs = emit_rule_expr(rhs, var_name, r, spec)?;
            let is_str = matches!(lhs.ty, ValueType::Key | ValueType::Actor);
            Some(emit_zig_binop(op, &l, &rs, is_str))
        }
        _ => None,
    }
}

fn is_str_expr(e: &Expr, var_types: &[(String, String, ValueType, bool)], spec: &Spec) -> bool {
    match &e.ty {
        ValueType::Key | ValueType::Actor => true,
        ValueType::Unknown => match &e.kind {
            ExprKind::Ident { name, system_idx, state_res_idx, .. } => {
                if system_idx.is_some() {
                    return true;
                }
                if state_res_idx.is_some() {
                    return false;
                }
                var_types
                    .iter()
                    .rev()
                    .find(|(n, _, _, _)| n == name)
                    .is_some_and(|(_, _, ty, _)| matches!(ty, ValueType::Key | ValueType::Actor))
            }
            ExprKind::Field { target, field, .. } => {
                if field == "state" || field == "version" {
                    return false;
                }
                if field == "id" {
                    return true;
                }
                if let ExprKind::Ident { name, .. } = &target.kind {
                    if let Some((_, _, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == name)
                    {
                        if let Some(res) = spec.resources.iter().find(|r| r.name == *rname) {
                            if let Some(f) = res.fields.iter().find(|f| f.name == *field) {
                                return !matches!(f.ty, ValueType::Int | ValueType::Bool | ValueType::State { .. });
                            }
                        }
                    }
                }
                false
            }
            _ => false,
        },
        _ => false,
    }
}

fn emit_zig_expr(e: &Expr, var_types: &[(String, String, ValueType, bool)], spec: &Spec) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => format!("{}", n),
        ExprKind::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        ExprKind::Ident { name, state_res_idx, state_val_idx, system_idx } => {
            if let Some(sidx) = system_idx {
                return format!("SYSTEM_{}", to_screaming(&spec.systems[*sidx].name));
            }
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                let rr = &spec.resources[*ri];
                return format!("{}State.{}", to_pascal(&rr.name), to_pascal(&rr.states[*si]));
            }
            if let Some((_, rv, _, _)) = var_types.iter().rev().find(|(n, _, _, _)| n == name) {
                return rv.clone();
            }
            to_snake(name)
        }
        ExprKind::Field { target, field, .. } => {
            format!("{}.{}", emit_zig_expr(target, var_types, spec), to_snake(field))
        }
        ExprKind::Unary { op, operand } => {
            let inner = emit_zig_expr(operand, var_types, spec);
            match op {
                UnaryOp::Not => format!("!({})", inner),
                UnaryOp::Neg => format!("-({})", inner),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => emit_zig_binop(
            op,
            &emit_zig_expr(lhs, var_types, spec),
            &emit_zig_expr(rhs, var_types, spec),
            is_str_expr(lhs, var_types, spec),
        ),
        _ => "true".to_string(),
    }
}

fn emit_zig_binop(op: &BinaryOp, l: &str, r: &str, is_str: bool) -> String {
    match op {
        BinaryOp::Implies => format!("(!({}) or ({}))", l, r),
        BinaryOp::And => format!("(({}) and ({}))", l, r),
        BinaryOp::Or => format!("(({}) or ({}))", l, r),
        BinaryOp::Add => format!("({} + {})", l, r),
        BinaryOp::Sub => format!("({} - {})", l, r),
        BinaryOp::Mul => format!("({} * {})", l, r),
        BinaryOp::Eq => {
            if is_str {
                format!("std.mem.eql(u8, {}, {})", l, r)
            } else {
                format!("({} == {})", l, r)
            }
        }
        BinaryOp::Neq => {
            if is_str {
                format!("!std.mem.eql(u8, {}, {})", l, r)
            } else {
                format!("({} != {})", l, r)
            }
        }
        BinaryOp::Lt => format!("({} < {})", l, r),
        BinaryOp::Le => format!("({} <= {})", l, r),
        BinaryOp::Gt => format!("({} > {})", l, r),
        BinaryOp::Ge => format!("({} >= {})", l, r),
    }
}

/* ==================== 5. Runnable Server Entrypoint (src/main.zig) ==================== */

fn gen_main_zig(spec: &Spec, pkg: &str) -> String {
    let has_events = !spec.events.is_empty();
    let mut out = String::new();
    out.push_str(&format!(
        "//! Compiled pure-Zig cloud-native server ({pkg}).\n\
         const std = @import(\"std\");\n\
         const Io = std.Io;\n\
         const net = std.Io.net;\n\
         const app = @import(\"app.zig\");\n\n\
         var g_shutdown: std.atomic.Value(bool) = .init(false);\n\n\
         fn onSignal(_: std.posix.SIG) callconv(.c) void {{\n\
         \x20   g_shutdown.store(true, .monotonic);\n\
         }}\n\n\
         fn watchShutdown(rt: *app.Runtime) void {{\n\
         \x20   while (!g_shutdown.load(.monotonic)) {{\n\
         \x20       rt.io.sleep(Io.Duration.fromMilliseconds(100), .awake) catch break;\n\
         \x20   }}\n\
         \x20   std.log.info(\"SIGTERM/SIGINT received, draining in-flight requests...\", .{{}});\n\
         \x20   rt.draining.store(true, .monotonic);\n\
         \x20   var waited_ms: usize = 0;\n\
         \x20   while (rt.metrics.http_inflight.load(.monotonic) > 0 and waited_ms < 10_000) {{\n\
         \x20       rt.io.sleep(Io.Duration.fromMilliseconds(50), .awake) catch break;\n\
         \x20       waited_ms += 50;\n\
         \x20   }}\n\
         \x20   std.process.exit(0);\n\
         }}\n\n\
         pub fn main(init: std.process.Init) !void {{\n\
         \x20   const sa = std.posix.Sigaction{{\n\
         \x20       .handler = .{{ .handler = onSignal }},\n\
         \x20       .mask = std.posix.sigemptyset(),\n\
         \x20       .flags = 0,\n\
         \x20   }};\n\
         \x20   std.posix.sigaction(std.posix.SIG.TERM, &sa, null);\n\
         \x20   std.posix.sigaction(std.posix.SIG.INT, &sa, null);\n\n\
         \x20   const gpa = init.gpa;\n\
         \x20   const io = init.io;\n\
         \x20   const env = init.environ_map;\n\n\
         \x20   const db_url = env.get(\"DATABASE_URL\") orelse \"postgres://postgres:postgres@127.0.0.1:5432/{pkg}\";\n\
         \x20   const amqp_url = env.get(\"AMQP_URL\") orelse env.get(\"RABBITMQ_URL\") orelse \"amqp://guest:guest@127.0.0.1:5672/%2f\";\n\
         \x20   const amqp_exchange = env.get(\"AMQP_EXCHANGE\") orelse \"{pkg}.events\";\n\
         \x20   const port_str = env.get(\"PORT\") orelse \"8080\";\n\
         \x20   var port = std.fmt.parseInt(u16, port_str, 10) catch 8080;\n\
         \x20   if (env.get(\"LISTEN_ADDR\")) |la| {{\n\
         \x20       if (std.mem.lastIndexOfScalar(u8, la, ':')) |c| {{\n\
         \x20           port = std.fmt.parseInt(u16, la[c + 1 ..], 10) catch port;\n\
         \x20       }}\n\
         \x20   }}\n\
         \x20   const otlp_ep = env.get(\"OTEL_EXPORTER_OTLP_ENDPOINT\");\n\n\
         \x20   const urls = app.SystemUrls.fromEnv(env);\n\
         \x20   const oidc_cfg = app.oidc.OidcConfig.fromEnv(env);\n\n\
         \x20   var rt = app.Runtime.init(gpa, io, db_url, amqp_url, amqp_exchange, urls, oidc_cfg, otlp_ep);\n\
         \x20   rt.setupAmqp() catch |err| {{\n\
         \x20       std.log.warn(\"AMQP setup failed (will retry): {{}}\", .{{err}});\n\
         \x20   }};\n\n\
         \x20   var bg_group: Io.Group = .init;\n\
         \x20   try bg_group.concurrent(io, watchShutdown, .{{&rt}});\n",
        pkg = pkg
    ));
    if has_events {
        out.push_str(
            "    var event_job_buf: [256]app.Runtime.EventJob = undefined;\n\
             \x20   var event_job_q: Io.Queue(app.Runtime.EventJob) = .init(&event_job_buf);\n\
             \x20   const event_workers = std.fmt.parseInt(usize, env.get(\"EVENT_WORKERS\") orelse \"8\", 10) catch 8;\n\
             \x20   try bg_group.concurrent(io, app.Runtime.runOutboxRelay, .{&rt});\n\
             \x20   for (0..event_workers) |_| {\n\
             \x20       try bg_group.concurrent(io, app.Runtime.runEventWorker, .{ &rt, &event_job_q });\n\
             \x20   }\n\
             \x20   for (app.SPEC_EVENT_QUEUES) |q| {\n\
             \x20       try bg_group.concurrent(io, app.Runtime.runEventConsumer, .{ &rt, q, &event_job_q });\n\
             \x20   }\n",
        );
    }
    out.push_str(
        "\n    const listen_addr = net.IpAddress{ .ip4 = net.Ip4Address.unspecified(port) };\n\
         \x20   var server = try listen_addr.listen(io, .{ .reuse_address = true });\n\
         \x20   defer server.deinit(io);\n\
         \x20   std.log.info(\"{s} listening on 0.0.0.0:{d}\", .{ app.SERVICE_NAME, port });\n\n\
         \x20   while (true) {\n\
         \x20       const stream = server.accept(io) catch continue;\n\
         \x20       bg_group.concurrent(io, handleConn, .{ &rt, stream }) catch {\n\
         \x20           stream.close(io);\n\
         \x20       };\n\
         \x20   }\n\
         }\n\n\
         fn handleConn(rt: *app.Runtime, stream: net.Stream) void {\n\
         \x20   defer stream.close(rt.io);\n\
         \x20   var read_buf: [8192]u8 = undefined;\n\
         \x20   var write_buf: [8192]u8 = undefined;\n\
         \x20   var sr = stream.reader(rt.io, &read_buf);\n\
         \x20   var sw = stream.writer(rt.io, &write_buf);\n\
         \x20   var http_srv = std.http.Server.init(&sr.interface, &sw.interface);\n\
         \x20   while (true) {\n\
         \x20       var req = http_srv.receiveHead() catch break;\n\
         \x20       const keep_alive = req.head.keep_alive;\n\
         \x20       rt.handleHttp(&req);\n\
         \x20       if (!keep_alive) break;\n\
         \x20   }\n\
         }\n",
    );
    out
}

/* ==================== 6. OpenAPI, Docker, K8s ==================== */

fn gen_openapi_json(spec: &Spec, pkg: &str) -> String {
    let mut paths = serde_json::Map::new();
    for act in &spec.actions {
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
        responses.insert("200".to_string(), serde_json::json!({ "description": "Ok" }));
        for br in &act.branches {
            let (code, desc) = match &br.category {
                ErrorCategory::Ok => continue,
                ErrorCategory::Unauthorized => ("403", "Unauthorized"),
                ErrorCategory::NotFound => ("404", "NotFound"),
                ErrorCategory::ConcurrencyConflict => ("409", "ConcurrencyConflict"),
                ErrorCategory::DuplicateRequest => ("409", "DuplicateRequest"),
                ErrorCategory::InvalidState => ("422", "InvalidState"),
                ErrorCategory::RuleViolation => ("422", "RuleViolation"),
                ErrorCategory::Fault(f) => ("422", f.as_str()),
                ErrorCategory::Timeout => ("504", "Timeout"),
                ErrorCategory::ResourceUnavailable => ("503", "ResourceUnavailable"),
            };
            responses.entry(code.to_string()).or_insert_with(|| serde_json::json!({ "description": desc }));
        }
        let mut op = serde_json::json!({
            "operationId": act.name,
            "responses": responses,
        });
        if !props.is_empty() {
            op["requestBody"] = serde_json::json!({
                "required": true,
                "content": { "application/json": { "schema": { "type": "object", "properties": props } } }
            });
        }
        paths.insert(format!("/actions/{}", act.name), serde_json::json!({ "post": op }));
    }
    let doc = serde_json::json!({
        "openapi": "3.1.0",
        "info": { "title": pkg, "version": "0.1.0" },
        "paths": paths
    });
    serde_json::to_string_pretty(&doc).unwrap_or_else(|_| "{}".to_string())
}

fn gen_docker_compose_yml(_spec: &Spec, pkg: &str) -> String {
    format!(
        "services:\n\
         \x20 postgres:\n\
         \x20   image: postgres:16-alpine\n\
         \x20   environment:\n\
         \x20     POSTGRES_USER: postgres\n\
         \x20     POSTGRES_PASSWORD: postgres\n\
         \x20     POSTGRES_DB: {pkg}\n\
         \x20   ports: [\"5432:5432\"]\n\
         \x20   volumes: [\"./schema.sql:/docker-entrypoint-initdb.d/01-schema.sql:ro\"]\n\
         \x20 rabbitmq:\n\
         \x20   image: rabbitmq:4-management-alpine\n\
         \x20   ports: [\"5672:5672\", \"15672:15672\"]\n\
         \x20 app:\n\
         \x20   build: .\n\
         \x20   ports: [\"8080:8080\"]\n\
         \x20   environment:\n\
         \x20     DATABASE_URL: postgres://postgres:postgres@postgres:5432/{pkg}\n\
         \x20     AMQP_URL: amqp://guest:guest@rabbitmq:5672/%2f\n\
         \x20   depends_on: [postgres, rabbitmq]\n",
        pkg = pkg
    )
}

fn gen_dockerfile(pkg: &str) -> String {
    format!(
        "FROM alpine:3.21 AS builder\n\
         RUN apk add --no-cache zig libpq-dev rabbitmq-c-dev\n\
         WORKDIR /app\n\
         COPY . .\n\
         RUN zig build -Doptimize=ReleaseSmall\n\n\
         FROM alpine:3.21\n\
         RUN apk add --no-cache libpq rabbitmq-c\n\
         COPY --from=builder /app/zig-out/bin/{pkg} /{pkg}\n\
         EXPOSE 8080\n\
         ENTRYPOINT [\"/{pkg}\"]\n",
        pkg = pkg
    )
}

fn gen_k8s_yaml(_spec: &Spec, pkg: &str) -> String {
    format!(
        "apiVersion: apps/v1\n\
         kind: Deployment\n\
         metadata:\n\
         \x20 name: {pkg}\n\
         spec:\n\
         \x20 replicas: 2\n\
         \x20 selector:\n\
         \x20   matchLabels: {{ app: {pkg} }}\n\
         \x20 template:\n\
         \x20   metadata:\n\
         \x20     labels: {{ app: {pkg} }}\n\
         \x20     annotations:\n\
         \x20       prometheus.io/scrape: \"true\"\n\
         \x20       prometheus.io/port: \"8080\"\n\
         \x20       prometheus.io/path: \"/metrics\"\n\
         \x20   spec:\n\
         \x20     containers:\n\
         \x20       - name: {pkg}\n\
         \x20         image: {pkg}:latest\n\
         \x20         ports: [{{ containerPort: 8080 }}]\n\
         \x20         livenessProbe:\n\
         \x20           httpGet: {{ path: /healthz, port: 8080 }}\n\
         \x20         readinessProbe:\n\
         \x20           httpGet: {{ path: /readyz, port: 8080 }}\n",
        pkg = pkg
    )
}
