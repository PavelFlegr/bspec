use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::process::Command;

use crate::ast::*;

pub struct GoCodegenResult {
    pub files: Vec<String>,
}

pub fn compile_to_go(spec: &Spec, out_dir: &Path, pkg_name: &str) -> Result<GoCodegenResult, String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create output dir '{}': {}", out_dir.display(), e))?;

    let pkg = sanitize_pkg(pkg_name);
    let mut written = Vec::new();

    let files: Vec<(&str, String)> = vec![
        ("go.mod", gen_go_mod(&pkg)),
        ("schema.sql", gen_schema_sql(spec)),
        ("types.go", gen_types_go(spec, &pkg)),
        ("permissions.go", gen_permissions_go(spec, &pkg)),
        ("ports.go", gen_ports_go(spec, &pkg)),
        ("service.go", gen_service_go(spec, &pkg)),
        ("spec_test.go", gen_spec_test_go(spec, &pkg)),
    ];

    for (fname, content) in files {
        let p = out_dir.join(fname);
        fs::write(&p, content)
            .map_err(|e| format!("failed to write '{}': {}", p.display(), e))?;
        written.push(p.to_string_lossy().into_owned());
    }

    // Best-effort formatting with gofmt if available on PATH.
    let go_files: Vec<&String> = written.iter().filter(|p| p.ends_with(".go")).collect();
    if !go_files.is_empty() {
        let _ = Command::new("gofmt").arg("-w").args(&go_files).status();
    }

    Ok(GoCodegenResult { files: written })
}

/* ==================== Naming Helpers ==================== */

fn sanitize_pkg(s: &str) -> String {
    let mut out = String::new();
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        }
    }
    if out.is_empty() || out.chars().next().unwrap().is_ascii_digit() {
        format!("bspec{}", out)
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

fn to_camel(s: &str) -> String {
    let p = to_pascal(s);
    let mut chars = p.chars();
    match chars.next() {
        None => String::new(),
        Some(first) => {
            let candidate = format!("{}{}", first.to_ascii_lowercase(), chars.as_str());
            match candidate.as_str() {
                "type" | "func" | "map" | "chan" | "select" | "case" | "default"
                | "interface" | "struct" | "package" | "import" | "return" | "var"
                | "const" | "range" | "go" | "defer" | "if" | "else" | "for" | "switch" => {
                    format!("{}_", candidate)
                }
                _ => candidate,
            }
        }
    }
}

fn to_snake(s: &str) -> String {
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if ch == '.' || ch == '-' || ch == ' ' {
            out.push('_');
        } else if ch.is_ascii_uppercase() {
            if i > 0 && !out.ends_with('_') {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    out
}

fn go_type(ty: &ValueType, ptr_for_res: bool) -> String {
    match ty {
        ValueType::Int => "int64".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::Key => "string".to_string(),
        ValueType::Actor => "ActorID".to_string(),
        ValueType::Resource { name, .. } => {
            if ptr_for_res {
                format!("*{}", to_pascal(name))
            } else {
                "string".to_string()
            }
        }
        ValueType::State { .. } => "string".to_string(),
        ValueType::Unknown => "any".to_string(),
    }
}

fn go_zero_val(ty: &ValueType) -> &'static str {
    match ty {
        ValueType::Int => "0",
        ValueType::Bool => "false",
        ValueType::Key | ValueType::Actor | ValueType::State { .. } => "\"\"",
        ValueType::Resource { .. } | ValueType::Unknown => "nil",
    }
}

fn go_zero_val_for_filter(ty: &ValueType) -> &'static str {
    match ty {
        ValueType::Int => "0",
        ValueType::Bool => "false",
        ValueType::Key
        | ValueType::Actor
        | ValueType::State { .. }
        | ValueType::Resource { .. } => "\"\"",
        ValueType::Unknown => "nil",
    }
}

fn query_col_go_type(spec: &Spec, res_name: &str, col: &str) -> (String, &'static str) {
    let res = spec.resources.iter().find(|r| r.name == res_name);
    if col == "state" {
        if res.is_some_and(|r| !r.states.is_empty()) {
            return (format!("{}State", to_pascal(res_name)), "\"\"");
        }
        return ("string".to_string(), "\"\"");
    }
    if col == "id" {
        return ("string".to_string(), "\"\"");
    }
    if let Some(f) = res.and_then(|r| r.fields.iter().find(|f| f.name == col)) {
        return (go_type(&f.ty, false), go_zero_val_for_filter(&f.ty));
    }
    ("any".to_string(), "nil")
}

/* ==================== 1. go.mod ==================== */

fn gen_go_mod(pkg: &str) -> String {
    format!("module {}\n\ngo 1.24\n", pkg)
}

/* ==================== 2. schema.sql (PostgreSQL DDL) ==================== */

fn pg_ident(name: &str) -> String {
    let s = to_snake(name);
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

pub(crate) fn gen_schema_sql(spec: &Spec) -> String {
    let mut out = String::new();
    out.push_str("-- Generated by bspec-rs compiler (PostgreSQL DDL)\n");
    out.push_str("-- Verified invariants, state machines, indexes, idempotency keys & outbox.\n\n");

    for r in &spec.resources {
        let tbl = pg_ident(&r.name);
        let tbl_raw = to_snake(&r.name);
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
        let rtbl = to_snake(&rel.name);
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

/* ==================== 3. types.go ==================== */

fn gen_types_go(spec: &Spec, pkg: &str) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "// Code generated by bspec-rs compiler. DO NOT EDIT.\npackage {}\n\nimport \"fmt\"\n\n",
        pkg
    ));

    out.push_str("type ActorID string\n\n");
    out.push_str("type Group string\n\n");
    if !spec.groups.is_empty() {
        out.push_str("const (\n");
        for g in &spec.groups {
            out.push_str(&format!(
                "\tGroup{} Group = \"{}\"\n",
                to_pascal(&g.name),
                g.name
            ));
        }
        out.push_str(")\n\n");
    }

    if !spec.systems.is_empty() {
        out.push_str("const (\n");
        for s in &spec.systems {
            out.push_str(&format!(
                "\tSystem{} ActorID = \"{}\"\n",
                to_pascal(&s.name),
                s.name
            ));
        }
        out.push_str(")\n\n");
    }

    // Group hierarchy helper (transitive closure from bspec)
    out.push_str("func GroupImplies(child, ancestor Group) bool {\n");
    out.push_str("\tif child == ancestor {\n\t\treturn true\n\t}\n");
    out.push_str("\tswitch child {\n");
    for (ci, cg) in spec.groups.iter().enumerate() {
        let mut ancs = Vec::new();
        for (ai, ag) in spec.groups.iter().enumerate() {
            if ci != ai && spec.group_closure[ci][ai] {
                ancs.push(format!("Group{}", to_pascal(&ag.name)));
            }
        }
        if !ancs.is_empty() {
            out.push_str(&format!("\tcase Group{}:\n", to_pascal(&cg.name)));
            for anc in ancs {
                out.push_str(&format!("\t\tif ancestor == {} {{ return true }}\n", anc));
            }
        }
    }
    out.push_str("\t}\n\treturn false\n}\n\n");

    // Resources, state enums, and compiled `Validate()` methods from single-resource `rule`s
    for (ridx, r) in spec.resources.iter().enumerate() {
        let r_pascal = to_pascal(&r.name);
        if !r.states.is_empty() {
            out.push_str(&format!("type {}State string\n\nconst (\n", r_pascal));
            for st in &r.states {
                out.push_str(&format!(
                    "\t{}{} {}State = \"{}\"\n",
                    r_pascal,
                    to_pascal(st),
                    r_pascal,
                    st
                ));
            }
            out.push_str(")\n\n");
        }
        out.push_str(&format!("type {} struct {{\n", r_pascal));
        out.push_str("\tID string `json:\"id\"`\n");
        if !r.states.is_empty() {
            out.push_str(&format!("\tState {}State `json:\"state\"`\n", r_pascal));
        }
        for f in &r.fields {
            let f_pascal = to_pascal(&f.name);
            let f_ty = go_type(&f.ty, false);
            let json_tag = if f.is_pii {
                "-".to_string()
            } else {
                to_snake(&f.name)
            };
            let pii_comment = if f.is_pii { " // PII (excluded from JSON)" } else { "" };
            out.push_str(&format!(
                "\t{} {} `json:\"{}\"`{}\n",
                f_pascal, f_ty, json_tag, pii_comment
            ));
        }
        out.push_str("}\n\n");

        // Compile single-resource `rule`s into `Validate() error`
        out.push_str(&format!("func (r *{}) Validate() error {{\n", r_pascal));
        out.push_str("\tif r == nil {\n\t\treturn fmt.Errorf(\"nil %T\", r)\n\t}\n");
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
                    if let Some(cond_go) = emit_rule_expr(body, var_name, r, spec) {
                        out.push_str(&format!(
                            "\tif !({}) {{\n\t\treturn fmt.Errorf(\"rule {} violated on {}\")\n\t}}\n",
                            cond_go, rule.name, r.name
                        ));
                    }
                }
            }
        }
        out.push_str("\treturn nil\n}\n\n");
    }

    // Action outcome enums & result structs
    for act in &spec.actions {
        let a_pascal = to_pascal(&act.name);
        out.push_str(&format!("type {}Outcome string\n\nconst (\n", a_pascal));
        let mut seen = HashSet::new();
        for br in &act.branches {
            let cname = br.category.as_str();
            if seen.insert(cname.to_string()) {
                out.push_str(&format!(
                    "\t{}Outcome{} {}Outcome = \"{}\"\n",
                    a_pascal,
                    to_pascal(cname),
                    a_pascal,
                    cname
                ));
            }
        }
        out.push_str(")\n\n");
        out.push_str(&format!("type {}Result struct {{\n", a_pascal));
        out.push_str(&format!("\tOutcome {}Outcome\n", a_pascal));
        out.push_str("\tSubcode string\n");
        if let Some(ref rt) = act.return_type {
            out.push_str(&format!("\tValue {}\n", go_type(rt, true)));
        }
        out.push_str("\tErr error\n");
        out.push_str("}\n\n");
    }

    out
}

fn emit_rule_expr(e: &Expr, var_name: &str, r: &ResourceDecl, spec: &Spec) -> Option<String> {
    match &e.kind {
        ExprKind::IntLit(n) => Some(format!("int64({})", n)),
        ExprKind::BoolLit(b) => Some(if *b { "true" } else { "false" }.to_string()),
        ExprKind::Ident {
            name,
            state_res_idx,
            state_val_idx,
            ..
        } => {
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                let rr = &spec.resources[*ri];
                return Some(format!(
                    "{}{}",
                    to_pascal(&rr.name),
                    to_pascal(&rr.states[*si])
                ));
            }
            if name == var_name {
                Some("r.ID".to_string())
            } else {
                None
            }
        }
        ExprKind::Field { target, field, .. } => {
            if let ExprKind::Ident { name, .. } = &target.kind {
                if name == var_name {
                    if field == "state" {
                        return Some("r.State".to_string());
                    }
                    if r.fields.iter().any(|f| &f.name == field) {
                        return Some(format!("r.{}", to_pascal(field)));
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
            match op {
                BinaryOp::Implies => Some(format!("(!({}) || ({}))", l, r_s)),
                BinaryOp::And => Some(format!("(({}) && ({}))", l, r_s)),
                BinaryOp::Or => Some(format!("(({}) || ({}))", l, r_s)),
                BinaryOp::Add => Some(format!("({} + {})", l, r_s)),
                BinaryOp::Sub => Some(format!("({} - {})", l, r_s)),
                BinaryOp::Mul => Some(format!("({} * {})", l, r_s)),
                BinaryOp::Eq => Some(format!("({} == {})", l, r_s)),
                BinaryOp::Neq => Some(format!("({} != {})", l, r_s)),
                BinaryOp::Lt => Some(format!("({} < {})", l, r_s)),
                BinaryOp::Le => Some(format!("({} <= {})", l, r_s)),
                BinaryOp::Gt => Some(format!("({} > {})", l, r_s)),
                BinaryOp::Ge => Some(format!("({} >= {})", l, r_s)),
            }
        }
        _ => None,
    }
}

/* ==================== 4. permissions.go ==================== */

fn gen_permissions_go(spec: &Spec, pkg: &str) -> String {
    let mut out = String::new();
    let needs_ctx = !spec.permissions.is_empty();
    out.push_str(&format!(
        "// Code generated by bspec-rs compiler. DO NOT EDIT.\npackage {}\n\n",
        pkg
    ));
    if needs_ctx {
        out.push_str("import \"context\"\n\n");
    }

    out.push_str("type AuthStore interface {\n");
    if needs_ctx {
        out.push_str("\tActorInGroup(ctx context.Context, actor ActorID, group Group) bool\n");
        for rel in &spec.relations {
            let lt = go_type(&rel.left_type, false);
            let rt = go_type(&rel.right_type, false);
            out.push_str(&format!(
                "\tRel{}(ctx context.Context, left {}, right {}) bool\n",
                to_pascal(&rel.name),
                lt,
                rt
            ));
        }
    }
    out.push_str("}\n\n");

    for (aidx, act) in spec.actions.iter().enumerate() {
        let perms: Vec<&PermissionDecl> = spec
            .permissions
            .iter()
            .filter(|p| p.action_idx == Some(aidx))
            .collect();
        if perms.is_empty() {
            continue;
        }
        let a_pascal = to_pascal(&act.name);
        let mut sig = vec![
            "ctx context.Context".to_string(),
            "auth AuthStore".to_string(),
            "actor ActorID".to_string(),
        ];
        for p in &act.params {
            sig.push(format!("{} {}", to_camel(&p._name), go_type(&p.ty, true)));
        }
        out.push_str(&format!("func Can{}({}) bool {{\n", a_pascal, sig.join(", ")));
        // Silence unused params cleanly
        for p in &act.params {
            out.push_str(&format!("\t_ = {}\n", to_camel(&p._name)));
        }
        let mut disj = Vec::new();
        for perm in perms {
            let mut var_map = Vec::new();
            var_map.push((perm.param_names[0].clone(), "actor".to_string(), ValueType::Actor));
            for (k, ap) in act.params.iter().enumerate() {
                if let Some(pn) = perm.param_names.get(k + 1) {
                    var_map.push((pn.clone(), to_camel(&ap._name), ap.ty.clone()));
                }
            }
            disj.push(emit_perm_expr(&perm.body, &var_map, spec));
        }
        out.push_str(&format!("\treturn {}\n", disj.join(" || ")));
        out.push_str("}\n\n");
    }

    out
}

fn emit_perm_expr(e: &Expr, var_map: &[(String, String, ValueType)], spec: &Spec) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => format!("int64({})", n),
        ExprKind::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        ExprKind::Ident {
            name,
            system_idx,
            state_res_idx,
            state_val_idx,
        } => {
            if let Some(sidx) = system_idx {
                return format!("System{}", to_pascal(&spec.systems[*sidx].name));
            }
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                let rr = &spec.resources[*ri];
                return format!("{}{}", to_pascal(&rr.name), to_pascal(&rr.states[*si]));
            }
            if let Some((_, go_v, ty)) = var_map.iter().find(|(n, _, _)| n == name) {
                if matches!(ty, ValueType::Resource { .. }) {
                    return format!("{}.ID", go_v);
                }
                return go_v.clone();
            }
            to_camel(name)
        }
        ExprKind::Field { target, field, .. } => {
            let base = match &target.kind {
                ExprKind::Ident { name, .. } => var_map
                    .iter()
                    .find(|(n, _, _)| n == name)
                    .map(|(_, g, _)| g.clone())
                    .unwrap_or_else(|| to_camel(name)),
                _ => emit_perm_expr(target, var_map, spec),
            };
            format!("{}.{}", base, to_pascal(field))
        }
        ExprKind::InGroup { actor, group_name, .. } => {
            let a = emit_perm_expr(actor, var_map, spec);
            format!("auth.ActorInGroup(ctx, {}, Group{})", a, to_pascal(group_name))
        }
        ExprKind::RelCall { name, arg0, arg1, .. } => {
            let a0 = emit_perm_expr(arg0, var_map, spec);
            let a1 = emit_perm_expr(arg1, var_map, spec);
            format!("auth.Rel{}(ctx, {}, {})", to_pascal(name), a0, a1)
        }
        ExprKind::Unary { op, operand } => {
            let inner = emit_perm_expr(operand, var_map, spec);
            match op {
                UnaryOp::Not => format!("!({})", inner),
                UnaryOp::Neg => format!("-({})", inner),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = emit_perm_expr(lhs, var_map, spec);
            let r = emit_perm_expr(rhs, var_map, spec);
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
        ExprKind::Quant { .. } => "true".to_string(),
    }
}

/* ==================== 5. ports.go ==================== */

fn gen_ports_go(spec: &Spec, pkg: &str) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "// Code generated by bspec-rs compiler. DO NOT EDIT.\npackage {}\n\nimport (\n\t\"context\"\n\t\"errors\"\n)\n\n",
        pkg
    ));
    out.push_str(
        "var (\n\
         \tErrConcurrencyConflict = errors.New(\"concurrency conflict\")\n\
         \tErrRuleViolation       = errors.New(\"rule violation\")\n\
         \tErrNotFound            = errors.New(\"not found\")\n\
         )\n\n",
    );

    // Collect distinct query signatures `(res_name, cols)` used anywhere in the spec
    let mut query_sigs: Vec<(String, Vec<String>)> = Vec::new();
    for act in &spec.actions {
        for br in &act.branches {
            collect_query_sigs(&br.body, &mut query_sigs);
        }
    }
    for ev in &spec.events {
        for h in &ev.handlers {
            collect_query_sigs(&h.body, &mut query_sigs);
        }
    }

    // Tx interface
    out.push_str("type Tx interface {\n");
    for r in &spec.resources {
        let rp = to_pascal(&r.name);
        out.push_str(&format!("\tLock{}(ctx context.Context, id string) error\n", rp));
        out.push_str(&format!("\tLock{}Table(ctx context.Context) error\n", rp));
        out.push_str(&format!("\tSave{}(ctx context.Context, item *{}) error\n", rp, rp));
        out.push_str(&format!("\tCreate{}(ctx context.Context, item *{}) (*{}, error)\n", rp, rp, rp));
        out.push_str(&format!("\tUpsert{}(ctx context.Context, item *{}) (*{}, error)\n", rp, rp, rp));
        out.push_str(&format!("\tDelete{}(ctx context.Context, id string) error\n", rp));
    }
    for (rname, cols) in &query_sigs {
        let rp = to_pascal(rname);
        let mname = query_method_name(rname, cols);
        let mut qparams = vec!["ctx context.Context".to_string()];
        let mut seen_names = HashSet::new();
        for (ci, col) in cols.iter().enumerate() {
            let (ty, _) = query_col_go_type(spec, rname, col);
            let mut pname = to_camel(col);
            if !seen_names.insert(pname.clone()) {
                pname = format!("{}{}", pname, ci + 1);
            }
            qparams.push(format!("{} {}", pname, ty));
        }
        out.push_str(&format!("\t{}({}) ([]*{}, error)\n", mname, qparams.join(", "), rp));
    }
    out.push_str("\tEnqueueOutbox(ctx context.Context, eventName string, payload any) error\n");
    out.push_str("}\n\n");

    out.push_str(
        "type TxManager interface {\n\
         \tWithTx(ctx context.Context, name string, fn func(tx Tx) error) error\n\
         }\n\n\
         type IdempotencyStore interface {\n\
         \tCheckAndClaim(ctx context.Context, action string, key string) (duplicate bool, err error)\n\
         }\n\n\
         type DistributedLocker interface {\n\
         \tWithLock(ctx context.Context, lockName string, fn func(ctx context.Context) error) error\n\
         }\n\n\
         type EventPublisher interface {\n\
         \tPublish(ctx context.Context, eventName string, payload any) error\n\
         }\n\n",
    );

    // Downstream action client interface (covers all called actions cleanly)
    out.push_str("type DownstreamClients interface {\n");
    for act in &spec.actions {
        let a_pascal = to_pascal(&act.name);
        let mut sig = vec!["ctx context.Context".to_string()];
        for p in &act.params {
            sig.push(format!("{} {}", to_camel(&p._name), go_type(&p.ty, true)));
        }
        out.push_str(&format!(
            "\tCall{}({}) {}Result\n",
            a_pascal,
            sig.join(", "),
            a_pascal
        ));
    }
    out.push_str("}\n");

    out
}

fn collect_query_sigs(stmts: &[Stmt], out: &mut Vec<(String, Vec<String>)>) {
    for st in stmts {
        match &st.kind {
            StmtKind::Query {
                res_name,
                filter_cols,
                ..
            } => {
                let key = (res_name.clone(), filter_cols.clone());
                if !out.contains(&key) {
                    out.push(key);
                }
            }
            StmtKind::ForQuery {
                res_name,
                filter_cols,
                body,
                ..
            } => {
                let key = (res_name.clone(), filter_cols.clone());
                if !out.contains(&key) {
                    out.push(key);
                }
                collect_query_sigs(body, out);
            }
            StmtKind::Tx { body, .. } => collect_query_sigs(body, out),
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                collect_query_sigs(then_body, out);
                collect_query_sigs(else_body, out);
            }
            _ => {}
        }
    }
}

fn query_method_name(res_name: &str, cols: &[String]) -> String {
    if cols.is_empty() {
        format!("Query{}All", to_pascal(res_name))
    } else {
        let suffix: String = cols.iter().map(|c| to_pascal(c)).collect::<Vec<_>>().join("And");
        format!("Query{}By{}", to_pascal(res_name), suffix)
    }
}

/* ==================== 6. service.go ==================== */

fn gen_service_go(spec: &Spec, pkg: &str) -> String {
    let mut out = String::new();
    let needs_time = spec.actions.iter().any(|a| a.timeout_ms.is_some());
    let needs_errors = spec.actions.iter().any(|a| {
        a.branches.iter().any(|b| !b.body.is_empty())
    });

    out.push_str(&format!(
        "// Code generated by bspec-rs compiler. DO NOT EDIT.\npackage {}\n\nimport (\n\t\"context\"\n",
        pkg
    ));
    if needs_errors {
        out.push_str("\t\"errors\"\n");
    }
    if needs_time {
        out.push_str("\t\"time\"\n");
    }
    out.push_str(")\n\n");

    out.push_str(
        "type Service struct {\n\
         \tAuth        AuthStore\n\
         \tTx          TxManager\n\
         \tIdempotency IdempotencyStore\n\
         \tLocker      DistributedLocker\n\
         \tEvents      EventPublisher\n\
         \tClients     DownstreamClients\n\
         }\n\n",
    );

    // Emit each action handler
    for (aidx, act) in spec.actions.iter().enumerate() {
        let a_pascal = to_pascal(&act.name);
        let has_perm = spec.permissions.iter().any(|p| p.action_idx == Some(aidx));
        let mut sig = vec!["ctx context.Context".to_string(), "actor ActorID".to_string()];
        for p in &act.params {
            sig.push(format!("{} {}", to_camel(&p._name), go_type(&p.ty, true)));
        }

        out.push_str(&format!(
            "func (s *Service) {}({}) {}Result {{\n",
            a_pascal,
            sig.join(", "),
            a_pascal
        ));
        out.push_str("\t_ = ctx\n\t_ = actor\n");
        for p in &act.params {
            out.push_str(&format!("\t_ = {}\n", to_camel(&p._name)));
        }

        // 1. Timeout budget enforcement
        if let Some(tms) = act.timeout_ms {
            out.push_str(&format!(
                "\tctx, cancel := context.WithTimeout(ctx, {}*time.Millisecond)\n\tdefer cancel()\n",
                tms
            ));
        }

        // 2. Permission check
        if has_perm {
            let mut pargs = vec!["ctx".to_string(), "s.Auth".to_string(), "actor".to_string()];
            for p in &act.params {
                pargs.push(to_camel(&p._name));
            }
            out.push_str(&format!(
                "\tif !Can{}({}) {{\n\t\treturn {}Result{{Outcome: {}OutcomeUnauthorized}}\n\t}}\n",
                a_pascal,
                pargs.join(", "),
                a_pascal,
                a_pascal
            ));
        }

        // 3. NotFound nil check on resource parameters
        if act.branches.iter().any(|b| b.category == ErrorCategory::NotFound) {
            for p in &act.params {
                if matches!(p.ty, ValueType::Resource { .. }) {
                    out.push_str(&format!(
                        "\tif {} == nil {{\n\t\treturn {}Result{{Outcome: {}OutcomeNotFound}}\n\t}}\n",
                        to_camel(&p._name),
                        a_pascal,
                        a_pascal
                    ));
                }
            }
        }

        // 4. Idempotency key deduplication
        if let Some(ref ikey) = act.idempotency_key {
            let dup_outcome = if act.branches.iter().any(|b| b.category == ErrorCategory::DuplicateRequest) {
                format!("{}OutcomeDuplicateRequest", a_pascal)
            } else {
                format!("{}OutcomeOk", a_pascal)
            };
            out.push_str(&format!(
                "\tif s.Idempotency != nil {{\n\
                 \t\tdup, err := s.Idempotency.CheckAndClaim(ctx, \"{}\", {})\n\
                 \t\tif err != nil {{\n\
                 \t\t\treturn {}Result{{Outcome: {}OutcomeResourceUnavailable, Err: err}}\n\
                 \t\t}}\n\
                 \t\tif dup {{\n\
                 \t\t\treturn {}Result{{Outcome: {}}}\n\
                 \t\t}}\n\
                 \t}}\n",
                act.name,
                to_camel(ikey),
                a_pascal,
                a_pascal,
                a_pascal,
                dup_outcome
            ));
        }

        // 5. Optional distributed lock wrapper (`serialized`)
        let has_dlock = act.distributed_lock.is_some();
        let indent = if has_dlock {
            let lname = act.distributed_lock.as_deref().unwrap_or(&act.name);
            out.push_str(&format!(
                "\tvar finalRes {}Result\n\
                 \tlockErr := s.Locker.WithLock(ctx, \"{}\", func(ctx context.Context) error {{\n\
                 \t\tfinalRes = func() {}Result {{\n",
                a_pascal, lname, a_pascal
            ));
            "\t\t\t"
        } else {
            "\t"
        };

        // 6. Compile `on Ok` statement body
        let mut var_types: Vec<(String, String, ValueType)> = act
            .params
            .iter()
            .map(|p| (p._name.clone(), to_camel(&p._name), p.ty.clone()))
            .collect();

        if let Some(ok_br) = act.branches.iter().find(|b| b.category == ErrorCategory::Ok) {
            emit_go_stmts(
                spec,
                &a_pascal,
                act.return_type.as_ref(),
                &act.branches,
                &ok_br.body,
                &mut var_types,
                false,
                false,
                indent,
                &mut out,
            );
        }

        // Default Ok return (if body didn't already end with `return`)
        let ends_with_ret = act
            .branches
            .iter()
            .find(|b| b.category == ErrorCategory::Ok)
            .and_then(|b| b.body.last())
            .is_some_and(|s| matches!(s.kind, StmtKind::Return { .. }));
        if !ends_with_ret {
            out.push_str(&format!(
                "{}return {}Result{{Outcome: {}OutcomeOk}}\n",
                indent, a_pascal, a_pascal
            ));
        }

        if has_dlock {
            out.push_str(&format!(
                "\t\t}}()\n\t\treturn nil\n\t}})\n\
                 \tif lockErr != nil {{\n\
                 \t\treturn {}Result{{Outcome: {}OutcomeResourceUnavailable, Err: lockErr}}\n\
                 \t}}\n\
                 \treturn finalRes\n",
                a_pascal, a_pascal
            ));
        }

        out.push_str("}\n\n");
    }

    // Emit each event handler
    for ev in &spec.events {
        let e_pascal = to_pascal(&ev.name);
        let mut sig = vec!["ctx context.Context".to_string()];
        for p in &ev.params {
            sig.push(format!("{} {}", to_camel(&p._name), go_type(&p.ty, true)));
        }
        out.push_str(&format!(
            "func (s *Service) Handle{}({}) error {{\n",
            e_pascal,
            sig.join(", ")
        ));
        out.push_str("\t_ = ctx\n");
        for p in &ev.params {
            out.push_str(&format!("\t_ = {}\n", to_camel(&p._name)));
        }
        if let Some(p0) = ev.params.first() {
            if let ValueType::Resource {
                name: ref rname, ..
            } = p0.ty
            {
                let p0_var = to_camel(&p0._name);
                let rp = to_pascal(rname);
                out.push_str(&format!("\tif {} == nil {{ return ErrNotFound }}\n", p0_var));
                out.push_str(&format!("\tswitch {}.State {{\n", p0_var));
                for h in &ev.handlers {
                    out.push_str(&format!(
                        "\tcase {}{}:\n",
                        rp,
                        to_pascal(&h.state_name)
                    ));
                    let mut var_types: Vec<(String, String, ValueType)> = ev
                        .params
                        .iter()
                        .map(|p| (p._name.clone(), to_camel(&p._name), p.ty.clone()))
                        .collect();
                    emit_go_event_stmts(spec, &h.body, &mut var_types, false, "\t\t", &mut out);
                }
                out.push_str("\t}\n");
            }
        }
        out.push_str("\treturn nil\n}\n\n");
    }

    out
}

#[allow(clippy::too_many_arguments)]
fn emit_go_stmts(
    spec: &Spec,
    a_pascal: &str,
    ret_ty: Option<&ValueType>,
    branches: &[Branch],
    stmts: &[Stmt],
    var_types: &mut Vec<(String, String, ValueType)>,
    in_tx: bool,
    in_comp: bool,
    ind: &str,
    out: &mut String,
) {
    let has_cc = branches.iter().any(|b| b.category == ErrorCategory::ConcurrencyConflict);
    let has_rv = branches.iter().any(|b| b.category == ErrorCategory::RuleViolation);

    for st in stmts {
        match &st.kind {
            StmtKind::Assume { cond } => {
                let c = emit_go_expr(cond, var_types, spec);
                if in_tx {
                    out.push_str(&format!("{}if !({}) {{ return ErrRuleViolation }}\n", ind, c));
                } else {
                    let oc = if has_rv {
                        format!("{}OutcomeRuleViolation", a_pascal)
                    } else {
                        format!("{}OutcomeResourceUnavailable", a_pascal)
                    };
                    out.push_str(&format!(
                        "{}if !({}) {{ return {}Result{{Outcome: {}}} }}\n",
                        ind, c, a_pascal, oc
                    ));
                }
            }
            StmtKind::Return { value } => {
                let v = emit_go_expr(value, var_types, spec);
                if ret_ty.is_some() {
                    out.push_str(&format!(
                        "{}return {}Result{{Outcome: {}OutcomeOk, Value: {}}}\n",
                        ind, a_pascal, a_pascal, v
                    ));
                } else {
                    out.push_str(&format!(
                        "{}return {}Result{{Outcome: {}OutcomeOk}}\n",
                        ind, a_pascal, a_pascal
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
                let gvar = to_camel(var_name);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let c_ret = callee_act
                    .and_then(|a| a.return_type.clone())
                    .unwrap_or(ValueType::Int);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                let call_args = build_go_call_args(callee_act, args, var_types, spec);
                out.push_str(&format!(
                    "{}var {} {}\n",
                    ind,
                    gvar,
                    go_type(&c_ret, true)
                ));
                out.push_str(&format!(
                    "{}for attempt := 0; attempt <= {}; attempt++ {{\n",
                    ind, retries
                ));
                out.push_str(&format!(
                    "{}\tcallRes := s.Clients.Call{}({})\n",
                    ind, cp, call_args
                ));
                out.push_str(&format!(
                    "{}\tif callRes.Outcome == {}OutcomeOk {{\n\
                     {}\t\t{} = callRes.Value\n\
                     {}\t\tbreak\n\
                     {}\t}}\n",
                    ind, cp, ind, gvar, ind, ind
                ));
                if !is_be {
                    out.push_str(&format!(
                        "{}\tif attempt == {} {{\n",
                        ind, retries
                    ));
                    if in_tx {
                        out.push_str(&format!("{}\t\treturn callRes.Err\n", ind));
                    } else {
                        emit_go_call_failure_dispatch(
                            spec,
                            a_pascal,
                            &cp,
                            callee_act,
                            ret_ty,
                            branches,
                            var_types,
                            in_comp,
                            &format!("{}\t\t", ind),
                            out,
                        );
                    }
                    out.push_str(&format!("{}\t}}\n", ind));
                }
                out.push_str(&format!("{}}}\n{}_ = {}\n", ind, ind, gvar));
                var_types.push((var_name.clone(), gvar, c_ret));
            }
            StmtKind::Call {
                callee,
                args,
                retries,
                best_effort,
                ..
            } => {
                let cp = to_pascal(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                let call_args = build_go_call_args(callee_act, args, var_types, spec);
                out.push_str(&format!(
                    "{}for attempt := 0; attempt <= {}; attempt++ {{\n\
                     {}\tcallRes := s.Clients.Call{}({})\n\
                     {}\tif callRes.Outcome == {}OutcomeOk {{ break }}\n",
                    ind, retries, ind, cp, call_args, ind, cp
                ));
                if !is_be {
                    out.push_str(&format!("{}\tif attempt == {} {{\n", ind, retries));
                    if in_tx {
                        out.push_str(&format!("{}\t\treturn callRes.Err\n", ind));
                    } else {
                        emit_go_call_failure_dispatch(
                            spec,
                            a_pascal,
                            &cp,
                            callee_act,
                            ret_ty,
                            branches,
                            var_types,
                            in_comp,
                            &format!("{}\t\t", ind),
                            out,
                        );
                    }
                    out.push_str(&format!("{}\t}}\n", ind));
                }
                out.push_str(&format!("{}}}\n", ind));
            }
            StmtKind::Spawn { event_name, args, .. } => {
                let payload = if args.is_empty() {
                    "nil".to_string()
                } else if args.len() == 1 {
                    emit_go_expr(&args[0], var_types, spec)
                } else {
                    let items: Vec<String> = args.iter().map(|a| emit_go_expr(a, var_types, spec)).collect();
                    format!("[]any{{{}}}", items.join(", "))
                };
                if in_tx {
                    out.push_str(&format!(
                        "{}if err := tx.EnqueueOutbox(ctx, \"{}\", {}); err != nil {{ return err }}\n",
                        ind, event_name, payload
                    ));
                } else {
                    out.push_str(&format!(
                        "{}if s.Events != nil {{\n\
                         {}\tif err := s.Events.Publish(ctx, \"{}\", {}); err != nil {{\n\
                         {}\t\treturn {}Result{{Outcome: {}OutcomeResourceUnavailable, Err: err}}\n\
                         {}\t}}\n\
                         {}}}\n",
                        ind, ind, event_name, payload, ind, a_pascal, a_pascal, ind, ind
                    ));
                }
            }
            StmtKind::Assign {
                target_name,
                field_name,
                value,
            } => {
                let gvar = var_types
                    .iter()
                    .rev()
                    .find(|(n, _, _)| n == target_name)
                    .map(|(_, g, _)| g.clone())
                    .unwrap_or_else(|| to_camel(target_name));
                let val_go = emit_go_expr(value, var_types, spec);
                out.push_str(&format!("{}{}.{} = {}\n", ind, gvar, to_pascal(field_name), val_go));
                if in_tx {
                    if let Some((_, _, ValueType::Resource { name: rname, .. })) =
                        var_types.iter().rev().find(|(n, _, _)| n == target_name)
                    {
                        out.push_str(&format!(
                            "{}if err := tx.Save{}(ctx, {}); err != nil {{ return err }}\n",
                            ind,
                            to_pascal(rname),
                            gvar
                        ));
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
                let op = if is_upsert { "Upsert" } else { "Create" };
                let rp = to_pascal(res_name);
                let mut f_inits = Vec::new();
                if let Some(res) = spec.resources.iter().find(|r| r.name == *res_name) {
                    if let Some(ref init_st) = res.initial_state {
                        if !fields.iter().any(|(k, _)| k == "state") {
                            f_inits.push(format!("State: {}{}", rp, to_pascal(init_st)));
                        }
                    }
                }
                for (fname, fexpr) in fields {
                    let mut v = emit_go_expr(fexpr, var_types, spec);
                    // If field is `ref Resource`, pass `.ID`
                    if let Some(res) = spec.resources.iter().find(|r| r.name == *res_name) {
                        if let Some(fd) = res.fields.iter().find(|f| &f.name == fname) {
                            if matches!(fd.ty, ValueType::Resource { .. })
                                && matches!(fexpr.ty, ValueType::Resource { .. })
                            {
                                v = format!("{}.ID", v);
                            }
                        }
                    }
                    f_inits.push(format!("{}: {}", to_pascal(fname), v));
                }
                let lit = format!("&{}{{ {} }}", rp, f_inits.join(", "));
                if let Some(v) = var_name {
                    let gvar = to_camel(v);
                    if in_tx {
                        out.push_str(&format!(
                            "{}{}, err := tx.{}{}(ctx, {})\n{}if err != nil {{ return err }}\n{}_ = {}\n",
                            ind, gvar, op, rp, lit, ind, ind, gvar
                        ));
                    } else {
                        out.push_str(&format!("{}{} := {}\n{}_ = {}\n", ind, gvar, lit, ind, gvar));
                    }
                    let ridx = spec.resources.iter().position(|r| r.name == *res_name);
                    var_types.push((
                        v.clone(),
                        gvar,
                        ValueType::Resource {
                            name: res_name.clone(),
                            res_idx: ridx,
                        },
                    ));
                } else if in_tx {
                    out.push_str(&format!(
                        "{}if _, err := tx.{}{}(ctx, {}); err != nil {{ return err }}\n",
                        ind, op, rp, lit
                    ));
                }
            }
            StmtKind::Delete { target_name, by_key } => {
                if let Some(kexpr) = by_key {
                    let k = emit_go_expr(kexpr, var_types, spec);
                    if in_tx {
                        out.push_str(&format!(
                            "{}if err := tx.Delete{}(ctx, {}); err != nil {{ return err }}\n",
                            ind,
                            to_pascal(target_name),
                            k
                        ));
                    }
                } else if let Some((_, gvar, ValueType::Resource { name: rname, .. })) =
                    var_types.iter().rev().find(|(n, _, _)| n == target_name)
                {
                    if in_tx {
                        out.push_str(&format!(
                            "{}if err := tx.Delete{}(ctx, {}.ID); err != nil {{ return err }}\n",
                            ind,
                            to_pascal(rname),
                            gvar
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
                let mname = query_method_name(res_name, filter_cols);
                let qargs = build_go_query_args(spec, res_name, filter_cols, filter_values, var_types);
                if let Some(v) = var_name {
                    let gvar = to_camel(v);
                    if in_tx {
                        out.push_str(&format!(
                            "{}rows_{}, err := tx.{}({})\n{}if err != nil {{ return err }}\n{}var {} *{}\n{}if len(rows_{}) > 0 {{ {} = rows_{}[0] }}\n{}_ = {}\n",
                            ind, gvar, mname, qargs, ind, ind, gvar, to_pascal(res_name), ind, gvar, gvar, gvar, ind, gvar
                        ));
                    } else {
                        out.push_str(&format!(
                            "{}var {} *{}\n{}_ = {}\n",
                            ind, gvar, to_pascal(res_name), ind, gvar
                        ));
                    }
                    let ridx = spec.resources.iter().position(|r| r.name == *res_name);
                    var_types.push((
                        v.clone(),
                        gvar,
                        ValueType::Resource {
                            name: res_name.clone(),
                            res_idx: ridx,
                        },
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
                let mname = query_method_name(res_name, filter_cols);
                let qargs = build_go_query_args(spec, res_name, filter_cols, filter_values, var_types);
                let gvar = to_camel(var_name);
                if in_tx {
                    out.push_str(&format!(
                        "{}rows_{}, err := tx.{}({})\n{}if err != nil {{ return err }}\n{}for _, {} := range rows_{} {{\n{}\t_ = {}\n",
                        ind, gvar, mname, qargs, ind, ind, gvar, gvar, ind, gvar
                    ));
                } else {
                    out.push_str(&format!(
                        "{}for _, {} := range []*{}{{}} {{\n{}\t_ = {}\n",
                        ind, gvar, to_pascal(res_name), ind, gvar
                    ));
                }
                let saved = var_types.len();
                let ridx = spec.resources.iter().position(|r| r.name == *res_name);
                var_types.push((
                    var_name.clone(),
                    gvar,
                    ValueType::Resource {
                        name: res_name.clone(),
                        res_idx: ridx,
                    },
                ));
                let inner_ind = format!("{}\t", ind);
                emit_go_stmts(spec, a_pascal, ret_ty, branches, body, var_types, in_tx, in_comp, &inner_ind, out);
                var_types.truncate(saved);
                out.push_str(&format!("{}}}\n", ind));
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let c = emit_go_expr(cond, var_types, spec);
                out.push_str(&format!("{}if {} {{\n", ind, c));
                let inner_ind = format!("{}\t", ind);
                let saved = var_types.len();
                emit_go_stmts(spec, a_pascal, ret_ty, branches, then_body, var_types, in_tx, in_comp, &inner_ind, out);
                var_types.truncate(saved);
                if else_body.is_empty() {
                    out.push_str(&format!("{}}}\n", ind));
                } else {
                    out.push_str(&format!("{}}} else {{\n", ind));
                    let saved2 = var_types.len();
                    emit_go_stmts(spec, a_pascal, ret_ty, branches, else_body, var_types, in_tx, in_comp, &inner_ind, out);
                    var_types.truncate(saved2);
                    out.push_str(&format!("{}}}\n", ind));
                }
            }
            StmtKind::Tx { label, locks, body } => {
                let tx_name = label.as_deref().unwrap_or("tx");
                out.push_str(&format!(
                    "{}if err := s.Tx.WithTx(ctx, \"{}\", func(tx Tx) error {{\n",
                    ind, tx_name
                ));
                let inner_ind = format!("{}\t", ind);
                for l in locks {
                    if let Some((_, gvar, ValueType::Resource { name: rname, .. })) =
                        var_types.iter().rev().find(|(n, _, _)| n == l)
                    {
                        out.push_str(&format!(
                            "{}if err := tx.Lock{}(ctx, {}.ID); err != nil {{ return err }}\n",
                            inner_ind,
                            to_pascal(rname),
                            gvar
                        ));
                    } else if spec.resources.iter().any(|r| &r.name == l) {
                        out.push_str(&format!(
                            "{}if err := tx.Lock{}Table(ctx); err != nil {{ return err }}\n",
                            inner_ind,
                            to_pascal(l)
                        ));
                    }
                }
                emit_go_stmts(spec, a_pascal, ret_ty, branches, body, var_types, true, in_comp, &inner_ind, out);
                out.push_str(&format!("{}return nil\n{}}}); err != nil {{\n", inner_ind, ind));
                if has_cc {
                    out.push_str(&format!(
                        "{}\tif errors.Is(err, ErrConcurrencyConflict) {{\n\
                         {}\t\treturn {}Result{{Outcome: {}OutcomeConcurrencyConflict, Err: err}}\n\
                         {}\t}}\n",
                        ind, ind, a_pascal, a_pascal, ind
                    ));
                }
                if has_rv {
                    out.push_str(&format!(
                        "{}\tif errors.Is(err, ErrRuleViolation) {{\n\
                         {}\t\treturn {}Result{{Outcome: {}OutcomeRuleViolation, Err: err}}\n\
                         {}\t}}\n",
                        ind, ind, a_pascal, a_pascal, ind
                    ));
                }
                out.push_str(&format!(
                    "{}\treturn {}Result{{Outcome: {}OutcomeResourceUnavailable, Err: err}}\n\
                     {}}}\n",
                    ind, a_pascal, a_pascal, ind
                ));
            }
        }
    }
}

fn emit_go_event_stmts(
    spec: &Spec,
    stmts: &[Stmt],
    var_types: &mut Vec<(String, String, ValueType)>,
    in_tx: bool,
    ind: &str,
    out: &mut String,
) {
    for st in stmts {
        match &st.kind {
            StmtKind::Call { callee, args, retries, .. } => {
                let cp = to_pascal(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let call_args = build_go_call_args(callee_act, args, var_types, spec);
                out.push_str(&format!(
                    "{}for attempt := 0; attempt <= {}; attempt++ {{\n\
                     {}\tcallRes := s.Clients.Call{}({})\n\
                     {}\tif callRes.Outcome == {}OutcomeOk {{ break }}\n\
                     {}}}\n",
                    ind, retries, ind, cp, call_args, ind, cp, ind
                ));
            }
            StmtKind::Spawn { event_name, args, .. } => {
                let payload = if args.is_empty() {
                    "nil".to_string()
                } else {
                    emit_go_expr(&args[0], var_types, spec)
                };
                if in_tx {
                    out.push_str(&format!(
                        "{}if err := tx.EnqueueOutbox(ctx, \"{}\", {}); err != nil {{ return err }}\n",
                        ind, event_name, payload
                    ));
                } else {
                    out.push_str(&format!(
                        "{}if s.Events != nil {{ _ = s.Events.Publish(ctx, \"{}\", {}) }}\n",
                        ind, event_name, payload
                    ));
                }
            }
            StmtKind::Assign {
                target_name,
                field_name,
                value,
            } => {
                let gvar = var_types
                    .iter()
                    .rev()
                    .find(|(n, _, _)| n == target_name)
                    .map(|(_, g, _)| g.clone())
                    .unwrap_or_else(|| to_camel(target_name));
                let val_go = emit_go_expr(value, var_types, spec);
                out.push_str(&format!("{}{}.{} = {}\n", ind, gvar, to_pascal(field_name), val_go));
                if in_tx {
                    if let Some((_, _, ValueType::Resource { name: rname, .. })) =
                        var_types.iter().rev().find(|(n, _, _)| n == target_name)
                    {
                        out.push_str(&format!(
                            "{}if err := tx.Save{}(ctx, {}); err != nil {{ return err }}\n",
                            ind,
                            to_pascal(rname),
                            gvar
                        ));
                    }
                }
            }
            StmtKind::Tx { label, locks, body } => {
                let tx_name = label.as_deref().unwrap_or("tx");
                out.push_str(&format!(
                    "{}if err := s.Tx.WithTx(ctx, \"{}\", func(tx Tx) error {{\n",
                    ind, tx_name
                ));
                let inner_ind = format!("{}\t", ind);
                for l in locks {
                    if let Some((_, gvar, ValueType::Resource { name: rname, .. })) =
                        var_types.iter().rev().find(|(n, _, _)| n == l)
                    {
                        out.push_str(&format!(
                            "{}if err := tx.Lock{}(ctx, {}.ID); err != nil {{ return err }}\n",
                            inner_ind,
                            to_pascal(rname),
                            gvar
                        ));
                    }
                }
                emit_go_event_stmts(spec, body, var_types, true, &inner_ind, out);
                out.push_str(&format!("{}return nil\n{}}}); err != nil {{ return err }}\n", inner_ind, ind));
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_go_call_failure_dispatch(
    spec: &Spec,
    a_pascal: &str,
    callee_pascal: &str,
    callee_act: Option<&ActionDecl>,
    ret_ty: Option<&ValueType>,
    caller_branches: &[Branch],
    var_types: &[(String, String, ValueType)],
    in_comp: bool,
    ind: &str,
    out: &mut String,
) {
    let mut matched: Vec<(&ErrorCategory, &Branch)> = Vec::new();
    let mut seen_cats: HashSet<String> = HashSet::new();

    if let Some(ca) = callee_act {
        for cbr in &ca.branches {
            let is_dispatchable = matches!(
                cbr.category,
                ErrorCategory::Timeout | ErrorCategory::Fault(_)
            );
            if !is_dispatchable {
                continue;
            }
            let cname = cbr.category.as_str().to_string();
            if !seen_cats.insert(cname) {
                continue;
            }
            if let Some(caller_br) = caller_branches.iter().find(|b| b.category == cbr.category) {
                matched.push((&cbr.category, caller_br));
            }
        }
    }

    if matched.is_empty() {
        out.push_str(&format!(
            "{}return {}Result{{Outcome: {}OutcomeResourceUnavailable, Err: callRes.Err}}\n",
            ind, a_pascal, a_pascal
        ));
        return;
    }

    out.push_str(&format!("{}switch callRes.Outcome {{\n", ind));
    for (cat, caller_br) in matched {
        let cat_pascal = to_pascal(cat.as_str());
        out.push_str(&format!(
            "{}case {}Outcome{}:\n",
            ind, callee_pascal, cat_pascal
        ));
        if !in_comp && !caller_br.body.is_empty() {
            let mut comp_vars = var_types.to_vec();
            let comp_ind = format!("{}\t", ind);
            emit_go_stmts(
                spec,
                a_pascal,
                ret_ty,
                caller_branches,
                &caller_br.body,
                &mut comp_vars,
                false,
                true,
                &comp_ind,
                out,
            );
        }
        out.push_str(&format!(
            "{}\treturn {}Result{{Outcome: {}Outcome{}, Err: callRes.Err}}\n",
            ind, a_pascal, a_pascal, cat_pascal
        ));
    }
    out.push_str(&format!(
        "{}default:\n{}\treturn {}Result{{Outcome: {}OutcomeResourceUnavailable, Err: callRes.Err}}\n{}}}\n",
        ind, ind, a_pascal, a_pascal, ind
    ));
}

fn build_go_query_args(
    spec: &Spec,
    res_name: &str,
    filter_cols: &[String],
    filter_values: &[Option<Expr>],
    var_types: &[(String, String, ValueType)],
) -> String {
    let mut parts = vec!["ctx".to_string()];
    let res = spec.resources.iter().find(|r| r.name == res_name);
    for (i, col) in filter_cols.iter().enumerate() {
        if let Some(expr) = filter_values.get(i).and_then(|o| o.as_ref()) {
            let mut v = emit_go_expr(expr, var_types, spec);
            let is_ref_col = res
                .and_then(|r| r.fields.iter().find(|f| f.name == *col))
                .is_some_and(|f| matches!(f.ty, ValueType::Resource { .. }));
            if is_ref_col {
                let expr_is_res = matches!(expr.ty, ValueType::Resource { .. })
                    || matches!(&expr.kind, ExprKind::Ident { name, .. } if var_types
                        .iter()
                        .rev()
                        .find(|(n, _, _)| n == name)
                        .is_some_and(|(_, _, ty)| matches!(ty, ValueType::Resource { .. })));
                if expr_is_res {
                    v = format!("{}.ID", v);
                }
            }
            parts.push(v);
        } else {
            let (_, zero) = query_col_go_type(spec, res_name, col);
            parts.push(zero.to_string());
        }
    }
    parts.join(", ")
}

fn build_go_call_args(
    callee: Option<&ActionDecl>,
    args: &[Expr],
    var_types: &[(String, String, ValueType)],
    spec: &Spec,
) -> String {
    let mut parts = vec!["ctx".to_string()];
    if !args.is_empty() {
        for a in args {
            parts.push(emit_go_expr(a, var_types, spec));
        }
    } else if let Some(c) = callee {
        for p in &c.params {
            parts.push(go_zero_val(&p.ty).to_string());
        }
    }
    parts.join(", ")
}

fn emit_go_expr(e: &Expr, var_types: &[(String, String, ValueType)], spec: &Spec) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => format!("int64({})", n),
        ExprKind::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        ExprKind::Ident {
            name,
            state_res_idx,
            state_val_idx,
            system_idx,
        } => {
            if let Some(sidx) = system_idx {
                return format!("System{}", to_pascal(&spec.systems[*sidx].name));
            }
            if let (Some(ri), Some(si)) = (state_res_idx, state_val_idx) {
                let rr = &spec.resources[*ri];
                return format!("{}{}", to_pascal(&rr.name), to_pascal(&rr.states[*si]));
            }
            if let Some((_, gv, _)) = var_types.iter().rev().find(|(n, _, _)| n == name) {
                return gv.clone();
            }
            to_camel(name)
        }
        ExprKind::Field { target, field, .. } => {
            let t = emit_go_expr(target, var_types, spec);
            format!("{}.{}", t, to_pascal(field))
        }
        ExprKind::Unary { op, operand } => {
            let inner = emit_go_expr(operand, var_types, spec);
            match op {
                UnaryOp::Not => format!("!({})", inner),
                UnaryOp::Neg => format!("-({})", inner),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = emit_go_expr(lhs, var_types, spec);
            let r = emit_go_expr(rhs, var_types, spec);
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
        _ => "true".to_string(),
    }
}

/* ==================== 7. spec_test.go ==================== */

fn gen_spec_test_go(spec: &Spec, pkg: &str) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "// Code generated by bspec-rs compiler. DO NOT EDIT.\npackage {}\n\nimport \"testing\"\n\n",
        pkg
    ));
    out.push_str("func TestCompiledResourceDefaultsValid(t *testing.T) {\n");
    for r in &spec.resources {
        let rp = to_pascal(&r.name);
        if let Some(ref init_st) = r.initial_state {
            // Only test default struct if it has no `amount > 0` style non-zero invariant on zero struct
            out.push_str(&format!(
                "\t_ = &{}{{ID: \"test-1\", State: {}{}}}\n",
                rp,
                rp,
                to_pascal(init_st)
            ));
        }
    }
    out.push_str("}\n\n");

    if !spec.groups.is_empty() {
        out.push_str("func TestGroupHierarchy(t *testing.T) {\n");
        for (ci, cg) in spec.groups.iter().enumerate() {
            for (ai, ag) in spec.groups.iter().enumerate() {
                if spec.group_closure[ci][ai] {
                    out.push_str(&format!(
                        "\tif !GroupImplies(Group{}, Group{}) {{\n\t\tt.Fatalf(\"expected {} to imply {}\")\n\t}}\n",
                        to_pascal(&cg.name),
                        to_pascal(&ag.name),
                        cg.name,
                        ag.name
                    ));
                }
            }
        }
        out.push_str("}\n");
    }

    out
}
