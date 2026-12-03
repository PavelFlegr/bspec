use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

use crate::ast::*;
use crate::codegen_go::gen_schema_sql;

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
        ("schema.sql".to_string(), gen_schema_sql(spec)),
        ("src/lib.rs".to_string(), gen_lib_rs()),
        ("src/types.rs".to_string(), gen_types_rs(spec)),
        ("src/permissions.rs".to_string(), gen_permissions_rs(spec)),
        ("src/ports.rs".to_string(), gen_ports_rs(spec)),
        ("src/service.rs".to_string(), gen_service_rs(spec)),
        ("src/tests.rs".to_string(), gen_tests_rs(spec)),
    ];

    for (rel, content) in files {
        let p = out_dir.join(&rel);
        fs::write(&p, content)
            .map_err(|e| format!("failed to write '{}': {}", p.display(), e))?;
        written.push(p.to_string_lossy().into_owned());
    }

    // Best-effort formatting with rustfmt if available on PATH.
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

/* ==================== Naming Helpers ==================== */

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

fn to_screaming(s: &str) -> String {
    to_snake(s).replace("r#", "").to_ascii_uppercase()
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

fn query_col_rust_type(spec: &Spec, res_name: &str, col: &str) -> (String, String) {
    let res = spec.resources.iter().find(|r| r.name == res_name);
    if col == "state" {
        if let Some(r) = res {
            if !r.states.is_empty() {
                let st_ty = format!("{}State", to_pascal(res_name));
                return (format!("Option<{}>", st_ty), format!("None::<{}>", st_ty));
            }
        }
        return ("&str".to_string(), "\"\"".to_string());
    }
    if col == "id" {
        return ("&str".to_string(), "\"\"".to_string());
    }
    if let Some(f) = res.and_then(|r| r.fields.iter().find(|f| f.name == col)) {
        return match &f.ty {
            ValueType::Int => ("i64".to_string(), "0i64".to_string()),
            ValueType::Bool => ("bool".to_string(), "false".to_string()),
            _ => ("&str".to_string(), "\"\"".to_string()),
        };
    }
    ("&str".to_string(), "\"\"".to_string())
}

/* ==================== 1. Cargo.toml & src/lib.rs ==================== */

fn gen_cargo_toml(crate_name: &str) -> String {
    format!(
        "[package]\n\
         name = \"{}\"\n\
         version = \"0.1.0\"\n\
         edition = \"2021\"\n\n\
         [dependencies]\n\
         tokio = {{ version = \"1\", features = [\"rt-multi-thread\", \"macros\", \"time\"] }}\n",
        crate_name
    )
}

fn gen_lib_rs() -> String {
    "// Code generated by bspec-rs compiler (async Tokio, zero-boxing RPITIT). DO NOT EDIT.\n\
     #![allow(unused_variables, unused_mut, dead_code, unused_parens, async_fn_in_trait, clippy::all)]\n\n\
     pub mod permissions;\n\
     pub mod ports;\n\
     pub mod service;\n\
     pub mod types;\n\n\
     pub use permissions::*;\n\
     pub use ports::*;\n\
     pub use service::*;\n\
     pub use types::*;\n\n\
     #[cfg(test)]\n\
     mod tests;\n"
        .to_string()
}

/* ==================== 2. src/types.rs ==================== */

fn gen_types_rs(spec: &Spec) -> String {
    let mut out = String::new();
    out.push_str("// Code generated by bspec-rs compiler. DO NOT EDIT.\n");
    out.push_str("use std::fmt;\n\n");
    out.push_str("pub type ActorId = String;\n\n");

    // Groups
    out.push_str("#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\n");
    out.push_str("pub enum Group {\n");
    if spec.groups.is_empty() {
        out.push_str("    None,\n");
    } else {
        for g in &spec.groups {
            out.push_str(&format!("    {},\n", to_pascal(&g.name)));
        }
    }
    out.push_str("}\n\n");

    out.push_str("impl Group {\n");
    out.push_str("    pub fn implies(self, ancestor: Group) -> bool {\n");
    out.push_str("        if self == ancestor {\n            return true;\n        }\n");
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
    out.push_str("    }\n}\n\n");

    // Systems
    for s in &spec.systems {
        out.push_str(&format!(
            "pub const SYSTEM_{}: &str = \"{}\";\n",
            to_screaming(&s.name),
            s.name
        ));
    }
    if !spec.systems.is_empty() {
        out.push('\n');
    }

    // Resources
    for (ridx, r) in spec.resources.iter().enumerate() {
        let rp = to_pascal(&r.name);
        if !r.states.is_empty() {
            out.push_str("#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\n");
            out.push_str(&format!("pub enum {}State {{\n", rp));
            for st in &r.states {
                out.push_str(&format!("    {},\n", to_pascal(st)));
            }
            out.push_str("}\n\n");

            let def = r
                .initial_state
                .as_deref()
                .unwrap_or_else(|| r.states[0].as_str());
            out.push_str(&format!(
                "impl Default for {}State {{\n    fn default() -> Self {{ Self::{} }}\n}}\n\n",
                rp,
                to_pascal(def)
            ));
        }

        out.push_str("#[derive(Clone, Default, PartialEq, Eq)]\n");
        out.push_str(&format!("pub struct {} {{\n", rp));
        out.push_str("    pub id: String,\n");
        if !r.states.is_empty() {
            out.push_str(&format!("    pub state: {}State,\n", rp));
        }
        for f in &r.fields {
            let fn_s = to_snake(&f.name);
            let fty = rust_owned_type(&f.ty, false);
            let pii_note = if f.is_pii { " // PII (redacted in Debug)" } else { "" };
            out.push_str(&format!("    pub {}: {},{}\n", fn_s, fty, pii_note));
        }
        out.push_str("}\n\n");

        // Custom Debug impl that automatically redacts PII fields
        out.push_str(&format!(
            "impl fmt::Debug for {} {{\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{\n        f.debug_struct(\"{}\")\n            .field(\"id\", &self.id)\n",
            rp, rp
        ));
        if !r.states.is_empty() {
            out.push_str("            .field(\"state\", &self.state)\n");
        }
        for f in &r.fields {
            let fn_s = to_snake(&f.name);
            if f.is_pii {
                out.push_str(&format!(
                    "            .field(\"{}\", &\"[REDACTED]\")\n",
                    f.name
                ));
            } else {
                out.push_str(&format!(
                    "            .field(\"{}\", &self.{})\n",
                    f.name, fn_s
                ));
            }
        }
        out.push_str("            .finish()\n    }\n}\n\n");

        // Compile single-resource `rule`s into `validate(&self) -> Result<(), String>`
        out.push_str(&format!(
            "impl {} {{\n    pub fn validate(&self) -> Result<(), String> {{\n",
            rp
        ));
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
                        out.push_str(&format!(
                            "        if !({}) {{\n            return Err(\"rule {} violated on {}\".to_string());\n        }}\n",
                            cond_rs, rule.name, r.name
                        ));
                    }
                }
            }
        }
        out.push_str("        Ok(())\n    }\n}\n\n");
    }

    // Action Outcomes & Results
    for act in &spec.actions {
        let ap = to_pascal(&act.name);
        out.push_str("#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\n");
        out.push_str(&format!("pub enum {}Outcome {{\n", ap));
        let mut seen = HashSet::new();
        for br in &act.branches {
            let cname = br.category.as_str();
            if seen.insert(cname.to_string()) {
                out.push_str(&format!("    {},\n", to_pascal(cname)));
            }
        }
        out.push_str("}\n\n");

        out.push_str("#[derive(Debug, Clone)]\n");
        out.push_str(&format!("pub struct {}Result {{\n", ap));
        out.push_str(&format!("    pub outcome: {}Outcome,\n", ap));
        out.push_str("    pub subcode: Option<String>,\n");
        if let Some(ref rt) = act.return_type {
            out.push_str(&format!("    pub value: Option<{}>,\n", rust_owned_type(rt, true)));
        }
        out.push_str("    pub err: Option<String>,\n");
        out.push_str("}\n\n");

        out.push_str(&format!("impl {}Result {{\n", ap));
        out.push_str(&format!(
            "    pub fn with_outcome(outcome: {}Outcome) -> Self {{\n        Self {{ outcome, subcode: None, {}err: None }}\n    }}\n",
            ap,
            if act.return_type.is_some() { "value: None, " } else { "" }
        ));
        out.push_str(&format!(
            "    pub fn with_err(outcome: {}Outcome, err: Option<String>) -> Self {{\n        Self {{ outcome, subcode: None, {}err }}\n    }}\n",
            ap,
            if act.return_type.is_some() { "value: None, " } else { "" }
        ));
        out.push_str("}\n\n");
    }

    out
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
                return Some(format!(
                    "{}State::{}",
                    to_pascal(&rr.name),
                    to_pascal(&rr.states[*si])
                ));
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

/* ==================== 3. src/permissions.rs ==================== */

fn gen_permissions_rs(spec: &Spec) -> String {
    let mut out = String::new();
    out.push_str("// Code generated by bspec-rs compiler. DO NOT EDIT.\n");
    out.push_str("use crate::ports::Ctx;\n");
    out.push_str("use crate::types::*;\n\n");

    out.push_str("pub trait AuthStore: Send + Sync {\n");
    out.push_str("    async fn actor_in_group(&self, ctx: &Ctx, actor: &str, group: Group) -> bool;\n");
    for rel in &spec.relations {
        let lt_s = if matches!(rel.left_type, ValueType::Resource { .. }) {
            "&str".to_string()
        } else {
            rust_param_type(&rel.left_type, false)
        };
        let rt_s = if matches!(rel.right_type, ValueType::Resource { .. }) {
            "&str".to_string()
        } else {
            rust_param_type(&rel.right_type, false)
        };
        out.push_str(&format!(
            "    async fn rel_{}(&self, ctx: &Ctx, left: {}, right: {}) -> bool;\n",
            to_snake(&rel.name),
            lt_s,
            rt_s
        ));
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
        let mut sig = vec![
            "ctx: &Ctx".to_string(),
            "auth: &A".to_string(),
            "actor: &str".to_string(),
        ];
        for p in &act.params {
            sig.push(format!(
                "{}: {}",
                to_snake(&p._name),
                rust_param_type(&p.ty, false)
            ));
        }
        out.push_str(&format!(
            "pub async fn can_{}<A: AuthStore>({}) -> bool {{\n",
            to_snake(&act.name),
            sig.join(", ")
        ));
        let mut disj = Vec::new();
        for perm in perms {
            let mut var_map = Vec::new();
            var_map.push((perm.param_names[0].clone(), "actor".to_string(), ValueType::Actor));
            for (k, ap) in act.params.iter().enumerate() {
                if let Some(pn) = perm.param_names.get(k + 1) {
                    var_map.push((pn.clone(), to_snake(&ap._name), ap.ty.clone()));
                }
            }
            disj.push(emit_perm_expr(&perm.body, &var_map, spec));
        }
        out.push_str(&format!("    {}\n}}\n\n", disj.join(" || ")));
    }

    out
}

fn emit_perm_expr(e: &Expr, var_map: &[(String, String, ValueType)], spec: &Spec) -> String {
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
                return format!(
                    "{}State::{}",
                    to_pascal(&rr.name),
                    to_pascal(&rr.states[*si])
                );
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
                _ => emit_perm_expr(target, var_map, spec),
            };
            format!("{}.{}", base, to_snake(field))
        }
        ExprKind::InGroup {
            actor, group_name, ..
        } => {
            let a = emit_perm_expr(actor, var_map, spec);
            format!(
                "auth.actor_in_group(ctx, {}, Group::{}).await",
                a,
                to_pascal(group_name)
            )
        }
        ExprKind::RelCall {
            name, arg0, arg1, ..
        } => {
            let a0 = emit_perm_expr(arg0, var_map, spec);
            let a1 = emit_perm_expr(arg1, var_map, spec);
            format!("auth.rel_{}(ctx, {}, {}).await", to_snake(name), a0, a1)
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
            emit_binop(op, &l, &r)
        }
        ExprKind::Quant { .. } => "true".to_string(),
    }
}

/* ==================== 4. src/ports.rs ==================== */

fn gen_ports_rs(spec: &Spec) -> String {
    let mut out = String::new();
    out.push_str("// Code generated by bspec-rs compiler. DO NOT EDIT.\n");
    out.push_str("use std::time::{Duration, Instant};\n");
    out.push_str("use crate::types::*;\n\n");

    out.push_str(
        "#[derive(Debug, Clone, Default)]\n\
         pub struct Ctx {\n\
         \x20   pub deadline: Option<Instant>,\n\
         }\n\n\
         impl Ctx {\n\
         \x20   pub fn with_timeout(&self, dur: Duration) -> Self {\n\
         \x20       let next = Instant::now() + dur;\n\
         \x20       let deadline = match self.deadline {\n\
         \x20           Some(prev) if prev < next => Some(prev),\n\
         \x20           _ => Some(next),\n\
         \x20       };\n\
         \x20       Self { deadline }\n\
         \x20   }\n\n\
         \x20   pub fn is_expired(&self) -> bool {\n\
         \x20       self.deadline.is_some_and(|d| Instant::now() >= d)\n\
         \x20   }\n\
         }\n\n\
         #[derive(Debug, Clone, PartialEq, Eq)]\n\
         pub enum TxError {\n\
         \x20   ConcurrencyConflict(String),\n\
         \x20   RuleViolation(String),\n\
         \x20   NotFound(String),\n\
         \x20   Other(String),\n\
         }\n\n",
    );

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

    // Async Tx trait (explicit commit/rollback — zero closure/HRTB/boxing overhead)
    out.push_str("pub trait Tx: Send {\n");
    for r in &spec.resources {
        let rp = to_pascal(&r.name);
        let rs = to_snake(&r.name);
        out.push_str(&format!(
            "    async fn lock_{}(&mut self, ctx: &Ctx, id: &str) -> Result<(), TxError>;\n",
            rs
        ));
        out.push_str(&format!(
            "    async fn lock_{}_table(&mut self, ctx: &Ctx) -> Result<(), TxError>;\n",
            rs
        ));
        out.push_str(&format!(
            "    async fn save_{}(&mut self, ctx: &Ctx, item: &{}) -> Result<(), TxError>;\n",
            rs, rp
        ));
        out.push_str(&format!(
            "    async fn create_{}(&mut self, ctx: &Ctx, item: {}) -> Result<{}, TxError>;\n",
            rs, rp, rp
        ));
        out.push_str(&format!(
            "    async fn upsert_{}(&mut self, ctx: &Ctx, item: {}) -> Result<{}, TxError>;\n",
            rs, rp, rp
        ));
        out.push_str(&format!(
            "    async fn delete_{}(&mut self, ctx: &Ctx, id: &str) -> Result<(), TxError>;\n",
            rs
        ));
    }
    for (rname, cols) in &query_sigs {
        let rp = to_pascal(rname);
        let mname = query_method_name(rname, cols);
        let mut qparams = vec!["&mut self".to_string(), "ctx: &Ctx".to_string()];
        let mut seen = HashSet::new();
        for (ci, col) in cols.iter().enumerate() {
            let (ty, _) = query_col_rust_type(spec, rname, col);
            let mut pname = to_snake(col);
            if !seen.insert(pname.clone()) {
                pname = format!("{}_{}", pname, ci + 1);
            }
            qparams.push(format!("{}: {}", pname, ty));
        }
        out.push_str(&format!(
            "    async fn {}({}) -> Result<Vec<{}>, TxError>;\n",
            mname,
            qparams.join(", "),
            rp
        ));
    }
    out.push_str(
        "    async fn enqueue_outbox(&mut self, ctx: &Ctx, event_name: &str, payload: String) -> Result<(), TxError>;\n\
         \x20   async fn commit(self, ctx: &Ctx) -> Result<(), TxError>;\n\
         \x20   async fn rollback(self, ctx: &Ctx) -> Result<(), TxError>;\n",
    );
    out.push_str("}\n\n");

    out.push_str(
        "pub trait TxManager: Send + Sync {\n\
         \x20   type TxHandle: Tx;\n\
         \x20   async fn begin_tx(&self, ctx: &Ctx, name: &str) -> Result<Self::TxHandle, TxError>;\n\
         }\n\n\
         pub trait IdempotencyStore: Send + Sync {\n\
         \x20   async fn check_and_claim(&self, ctx: &Ctx, action: &str, key: &str) -> Result<bool, String>;\n\
         }\n\n\
         pub trait DistributedLocker: Send + Sync {\n\
         \x20   type Guard: Send;\n\
         \x20   async fn acquire(&self, ctx: &Ctx, lock_name: &str) -> Result<Self::Guard, String>;\n\
         \x20   async fn release(&self, ctx: &Ctx, guard: Self::Guard) -> Result<(), String>;\n\
         }\n\n\
         pub trait EventPublisher: Send + Sync {\n\
         \x20   async fn publish(&self, ctx: &Ctx, event_name: &str, payload: String) -> Result<(), String>;\n\
         }\n\n\
         /// Default no-op adapter for optional IdempotencyStore / DistributedLocker / EventPublisher.\n\
         #[derive(Debug, Clone, Copy, Default)]\n\
         pub struct NoopPort;\n\n\
         impl IdempotencyStore for NoopPort {\n\
         \x20   async fn check_and_claim(&self, _ctx: &Ctx, _action: &str, _key: &str) -> Result<bool, String> {\n\
         \x20       Ok(false)\n\
         \x20   }\n\
         }\n\n\
         impl DistributedLocker for NoopPort {\n\
         \x20   type Guard = ();\n\
         \x20   async fn acquire(&self, _ctx: &Ctx, _lock_name: &str) -> Result<(), String> {\n\
         \x20       Ok(())\n\
         \x20   }\n\
         \x20   async fn release(&self, _ctx: &Ctx, _guard: ()) -> Result<(), String> {\n\
         \x20       Ok(())\n\
         \x20   }\n\
         }\n\n\
         impl EventPublisher for NoopPort {\n\
         \x20   async fn publish(&self, _ctx: &Ctx, _event_name: &str, _payload: String) -> Result<(), String> {\n\
         \x20       Ok(())\n\
         \x20   }\n\
         }\n\n",
    );

    // Async downstream clients trait
    out.push_str("pub trait DownstreamClients: Send + Sync {\n");
    for act in &spec.actions {
        let ap = to_pascal(&act.name);
        let mut sig = vec!["&self".to_string(), "ctx: &Ctx".to_string()];
        for p in &act.params {
            sig.push(format!(
                "{}: {}",
                to_snake(&p._name),
                rust_param_type(&p.ty, false)
            ));
        }
        out.push_str(&format!(
            "    async fn call_{}({}) -> {}Result;\n",
            to_snake(&act.name),
            sig.join(", "),
            ap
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
        format!("query_{}_all", to_snake(res_name))
    } else {
        let suffix: String = cols
            .iter()
            .map(|c| to_snake(c))
            .collect::<Vec<_>>()
            .join("_and_");
        format!("query_{}_by_{}", to_snake(res_name), suffix)
    }
}

/* ==================== 5. Auto-Parallelization Analyzer ==================== */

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

fn scan_stmt_effects(
    stmts: &[Stmt],
    param_res: &[(String, String)],
    eff: &mut CalleeEffects,
) {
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

/// Returns how many consecutive statements starting at `stmts[start]` can be
/// safely executed concurrently via `tokio::join!`.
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

/* ==================== 6. src/service.rs ==================== */

fn gen_service_rs(spec: &Spec) -> String {
    let mut out = String::new();
    out.push_str("// Code generated by bspec-rs compiler (async Tokio, zero-boxing). DO NOT EDIT.\n");
    if spec.actions.iter().any(|a| a.timeout_ms.is_some()) {
        out.push_str("use std::time::Duration;\n");
    }
    out.push_str("use crate::permissions::*;\n");
    out.push_str("use crate::ports::*;\n");
    out.push_str("use crate::types::*;\n\n");

    out.push_str(
        "pub struct Service<A, T, C, I = NoopPort, L = NoopPort, E = NoopPort>\n\
         where\n\
         \x20   A: AuthStore,\n\
         \x20   T: TxManager,\n\
         \x20   C: DownstreamClients,\n\
         \x20   I: IdempotencyStore,\n\
         \x20   L: DistributedLocker,\n\
         \x20   E: EventPublisher,\n\
         {\n\
         \x20   pub auth: A,\n\
         \x20   pub tx: T,\n\
         \x20   pub clients: C,\n\
         \x20   pub idempotency: I,\n\
         \x20   pub locker: L,\n\
         \x20   pub events: E,\n\
         }\n\n\
         impl<A, T, C, I, L, E> Service<A, T, C, I, L, E>\n\
         where\n\
         \x20   A: AuthStore,\n\
         \x20   T: TxManager,\n\
         \x20   C: DownstreamClients,\n\
         \x20   I: IdempotencyStore,\n\
         \x20   L: DistributedLocker,\n\
         \x20   E: EventPublisher,\n\
         {\n",
    );

    // Emit each action
    for (aidx, act) in spec.actions.iter().enumerate() {
        let ap = to_pascal(&act.name);
        let asn = to_snake(&act.name);
        let has_perm = spec.permissions.iter().any(|p| p.action_idx == Some(aidx));
        let mut sig = vec![
            "&self".to_string(),
            "ctx: &Ctx".to_string(),
            "actor: &str".to_string(),
        ];
        for p in &act.params {
            sig.push(format!(
                "{}: {}",
                to_snake(&p._name),
                rust_param_type(&p.ty, true)
            ));
        }

        out.push_str(&format!(
            "    pub async fn {}({}) -> {}Result {{\n",
            asn,
            sig.join(", "),
            ap
        ));

        // 1. Real async timeout budget wrapper via `tokio::time::timeout`
        let has_timeout = act.timeout_ms.is_some();
        let ind = if let Some(tms) = act.timeout_ms {
            out.push_str(&format!(
                "        let ctx_owned = ctx.with_timeout(Duration::from_millis({}));\n\
                 \x20       let ctx = &ctx_owned;\n\
                 \x20       let __res = tokio::time::timeout(Duration::from_millis({}), async {{\n",
                tms, tms
            ));
            "            "
        } else {
            "        "
        };

        // 2. Permission check
        if has_perm {
            let mut pargs = vec!["ctx".to_string(), "&self.auth".to_string(), "actor".to_string()];
            for p in &act.params {
                if matches!(p.ty, ValueType::Resource { .. }) {
                    pargs.push(format!("&*{}", to_snake(&p._name)));
                } else {
                    pargs.push(to_snake(&p._name));
                }
            }
            out.push_str(&format!(
                "{}if !can_{}({}).await {{\n{}    return {}Result::with_outcome({}Outcome::Unauthorized);\n{}}}\n",
                ind,
                asn,
                pargs.join(", "),
                ind,
                ap,
                ap,
                ind
            ));
        }

        // 3. Idempotency key deduplication
        if let Some(ref ikey) = act.idempotency_key {
            let dup_outcome = if act
                .branches
                .iter()
                .any(|b| b.category == ErrorCategory::DuplicateRequest)
            {
                format!("{}Outcome::DuplicateRequest", ap)
            } else {
                format!("{}Outcome::Ok", ap)
            };
            out.push_str(&format!(
                "{}match self.idempotency.check_and_claim(ctx, \"{}\", {}).await {{\n\
                 {}    Ok(true) => return {}Result::with_outcome({}),\n\
                 {}    Ok(false) => {{}}\n\
                 {}    Err(e) => return {}Result::with_err({}Outcome::ResourceUnavailable, Some(e)),\n\
                 {}}}\n",
                ind,
                act.name,
                to_snake(ikey),
                ind,
                ap,
                dup_outcome,
                ind,
                ind,
                ap,
                ap,
                ind
            ));
        }

        // 4. Optional distributed lock (`serialized`)
        let has_dlock = act.distributed_lock.is_some();
        if let Some(ref lname) = act.distributed_lock {
            out.push_str(&format!(
                "{}let __lock_guard = match self.locker.acquire(ctx, \"{}\").await {{\n\
                 {}    Ok(g) => g,\n\
                 {}    Err(e) => return {}Result::with_err({}Outcome::ResourceUnavailable, Some(e)),\n\
                 {}}};\n",
                ind, lname, ind, ind, ap, ap, ind
            ));
        }

        // 5. Compile `on Ok` statement body
        let mut var_types: Vec<(String, String, ValueType, bool)> = act
            .params
            .iter()
            .map(|p| {
                let is_ref =
                    matches!(p.ty, ValueType::Resource { .. } | ValueType::Key | ValueType::Actor);
                (p._name.clone(), to_snake(&p._name), p.ty.clone(), is_ref)
            })
            .collect();

        let body_ind = if has_dlock {
            out.push_str(&format!("{}let __body_res: {}Result = async {{\n", ind, ap));
            format!("{}    ", ind)
        } else {
            ind.to_string()
        };

        if let Some(ok_br) = act.branches.iter().find(|b| b.category == ErrorCategory::Ok) {
            emit_rust_stmts(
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
                "{}return {}Result::with_outcome({}Outcome::Ok);\n",
                body_ind, ap, ap
            ));
        }

        if has_dlock {
            out.push_str(&format!(
                "{}}}.await;\n\
                 {}let _ = self.locker.release(ctx, __lock_guard).await;\n\
                 {}return __body_res;\n",
                ind, ind, ind
            ));
        }

        if has_timeout {
            let timeout_outcome = if act.branches.iter().any(|b| b.category == ErrorCategory::Timeout)
            {
                format!("{}Outcome::Timeout", ap)
            } else {
                format!("{}Outcome::ResourceUnavailable", ap)
            };
            out.push_str(&format!(
                "        }}).await;\n\
                 \x20       match __res {{\n\
                 \x20           Ok(res) => res,\n\
                 \x20           Err(_) => {}Result::with_err({}, Some(\"action timeout exceeded\".to_string())),\n\
                 \x20       }}\n",
                ap, timeout_outcome
            ));
        }

        out.push_str("    }\n\n");
    }

    // Emit each event handler
    for ev in &spec.events {
        let esn = to_snake(&ev.name);
        let mut sig = vec!["&self".to_string(), "ctx: &Ctx".to_string()];
        for p in &ev.params {
            sig.push(format!(
                "{}: {}",
                to_snake(&p._name),
                rust_param_type(&p.ty, true)
            ));
        }
        out.push_str(&format!(
            "    pub async fn handle_{}({}) -> Result<(), TxError> {{\n",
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
                    let mut var_types: Vec<(String, String, ValueType, bool)> = ev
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
                    emit_rust_event_stmts(
                        spec,
                        &h.body,
                        &mut var_types,
                        false,
                        "                ",
                        &mut out,
                    );
                    out.push_str("            }\n");
                }
                out.push_str("        }\n");
            }
        }
        out.push_str("        Ok(())\n    }\n\n");
    }

    out.push_str("}\n");
    out
}

#[allow(clippy::too_many_arguments)]
fn emit_rust_stmts(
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
    let has_cc = branches
        .iter()
        .any(|b| b.category == ErrorCategory::ConcurrencyConflict);
    let has_rv = branches
        .iter()
        .any(|b| b.category == ErrorCategory::RuleViolation);

    let mut idx = 0;
    while idx < stmts.len() {
        // Automatic parallelization of independent consecutive call statements via `tokio::join!`
        if !in_tx && !in_comp {
            let batch_len = parallel_call_batch_len(spec, stmts, idx);
            if batch_len >= 2 {
                emit_rust_parallel_call_batch(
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
                    out.push_str(&format!(
                        "{}if !({}) {{ return Err(TxError::RuleViolation(\"assume failed\".to_string())); }}\n",
                        ind, c
                    ));
                } else {
                    let oc = if has_rv {
                        format!("{}Outcome::RuleViolation", ap)
                    } else {
                        format!("{}Outcome::ResourceUnavailable", ap)
                    };
                    out.push_str(&format!(
                        "{}if !({}) {{ return {}Result::with_outcome({}); }}\n",
                        ind, c, ap, oc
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
                        "{}return {}Result {{ outcome: {}Outcome::Ok, subcode: None, value: Some({}), err: None }};\n",
                        ind, ap, ap, v_owned
                    ));
                } else {
                    out.push_str(&format!(
                        "{}return {}Result::with_outcome({}Outcome::Ok);\n",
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
                let call_args = build_rust_call_args(callee_act, args, var_types, spec);

                out.push_str(&format!(
                    "{}let mut {} = {};\n",
                    ind,
                    rvar,
                    rust_zero_expr(&c_ret, true)
                ));
                out.push_str(&format!("{}for attempt in 0..={} {{\n", ind, retries));
                out.push_str(&format!(
                    "{}    let call_res = self.clients.call_{}({}).await;\n",
                    ind, csn, call_args
                ));
                out.push_str(&format!(
                    "{}    if call_res.outcome == {}Outcome::Ok {{\n\
                     {}        if let Some(v) = call_res.value {{ {} = v; }}\n\
                     {}        break;\n\
                     {}    }}\n",
                    ind, cp, ind, rvar, ind, ind
                ));
                if !is_be {
                    out.push_str(&format!("{}    if attempt == {} {{\n", ind, retries));
                    if in_tx {
                        out.push_str(&format!(
                            "{}        return Err(TxError::Other(call_res.err.unwrap_or_default()));\n",
                            ind
                        ));
                    } else {
                        emit_rust_call_failure_dispatch(
                            spec,
                            ap,
                            &cp,
                            callee_act,
                            ret_ty,
                            branches,
                            var_types,
                            in_comp,
                            "call_res",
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
                let call_args = build_rust_call_args(callee_act, args, var_types, spec);

                out.push_str(&format!(
                    "{}for attempt in 0..={} {{\n\
                     {}    let call_res = self.clients.call_{}({}).await;\n\
                     {}    if call_res.outcome == {}Outcome::Ok {{ break; }}\n",
                    ind, retries, ind, csn, call_args, ind, cp
                ));
                if !is_be {
                    out.push_str(&format!("{}    if attempt == {} {{\n", ind, retries));
                    if in_tx {
                        out.push_str(&format!(
                            "{}        return Err(TxError::Other(call_res.err.unwrap_or_default()));\n",
                            ind
                        ));
                    } else {
                        emit_rust_call_failure_dispatch(
                            spec,
                            ap,
                            &cp,
                            callee_act,
                            ret_ty,
                            branches,
                            var_types,
                            in_comp,
                            "call_res",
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
                    let parts: Vec<String> = args
                        .iter()
                        .map(|a| {
                            format!("format!(\"{{:?}}\", {})", emit_rust_expr(a, var_types, spec))
                        })
                        .collect();
                    if parts.len() == 1 {
                        parts[0].clone()
                    } else {
                        format!("[{}].join(\", \")", parts.join(", "))
                    }
                };
                if in_tx {
                    out.push_str(&format!(
                        "{}tx.enqueue_outbox(ctx, \"{}\", {}).await?;\n",
                        ind, event_name, payload
                    ));
                } else {
                    out.push_str(&format!(
                        "{}if let Err(e) = self.events.publish(ctx, \"{}\", {}).await {{\n\
                         {}    return {}Result::with_err({}Outcome::ResourceUnavailable, Some(e));\n\
                         {}}}\n",
                        ind, event_name, payload, ind, ap, ap, ind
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
                out.push_str(&format!(
                    "{}{}.{} = {};\n",
                    ind,
                    rvar,
                    to_snake(field_name),
                    val_rs
                ));
                if in_tx {
                    if let Some((_, _, ValueType::Resource { name: rname, .. }, is_ref)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == target_name)
                    {
                        let arg = if *is_ref {
                            format!("&*{}", rvar)
                        } else {
                            format!("&{}", rvar)
                        };
                        out.push_str(&format!(
                            "{}tx.save_{}(ctx, {}).await?;\n",
                            ind,
                            to_snake(rname),
                            arg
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
                let op = if is_upsert { "upsert" } else { "create" };
                let rp = to_pascal(res_name);
                let rsn = to_snake(res_name);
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
                                        v = format!("{}.to_string()", v);
                                    }
                                }
                                ValueType::Key | ValueType::Actor => {
                                    v = format!("{}.to_string()", v);
                                }
                                _ => {}
                            }
                        }
                    }
                    f_inits.push(format!("{}: {}", to_snake(fname), v));
                }
                let lit = format!("{} {{ {}, ..Default::default() }}", rp, f_inits.join(", "));
                if let Some(v) = var_name {
                    let rvar = to_snake(v);
                    if in_tx {
                        out.push_str(&format!(
                            "{}let mut {} = tx.{}_{}(ctx, {}).await?;\n",
                            ind, rvar, op, rsn, lit
                        ));
                    } else {
                        out.push_str(&format!("{}let mut {} = {};\n", ind, rvar, lit));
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
                } else if in_tx {
                    out.push_str(&format!(
                        "{}let _ = tx.{}_{}(ctx, {}).await?;\n",
                        ind, op, rsn, lit
                    ));
                }
            }
            StmtKind::Delete { target_name, by_key } => {
                if let Some(kexpr) = by_key {
                    let k = emit_rust_expr(kexpr, var_types, spec);
                    if in_tx {
                        out.push_str(&format!(
                            "{}tx.delete_{}(ctx, {}).await?;\n",
                            ind,
                            to_snake(target_name),
                            k
                        ));
                    }
                } else if let Some((_, rvar, ValueType::Resource { name: rname, .. }, _)) =
                    var_types.iter().rev().find(|(n, _, _, _)| n == target_name)
                {
                    if in_tx {
                        out.push_str(&format!(
                            "{}tx.delete_{}(ctx, &{}.id).await?;\n",
                            ind,
                            to_snake(rname),
                            rvar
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
                let qargs =
                    build_rust_query_args(spec, res_name, filter_cols, filter_values, var_types);
                if let Some(v) = var_name {
                    let rvar = to_snake(v);
                    if in_tx {
                        out.push_str(&format!(
                            "{}let rows_{} = tx.{}({}).await?;\n\
                             {}let mut {} = rows_{}.into_iter().next().unwrap_or_default();\n",
                            ind, rvar, mname, qargs, ind, rvar, rvar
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
                let mname = query_method_name(res_name, filter_cols);
                let qargs =
                    build_rust_query_args(spec, res_name, filter_cols, filter_values, var_types);
                let rvar = to_snake(var_name);
                if in_tx {
                    out.push_str(&format!(
                        "{}for mut {} in tx.{}({}).await? {{\n",
                        ind, rvar, mname, qargs
                    ));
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
                emit_rust_stmts(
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
                emit_rust_stmts(
                    spec, ap, ret_ty, branches, then_body, var_types, in_tx, in_comp, &inner_ind,
                    out,
                );
                var_types.truncate(saved);
                if else_body.is_empty() {
                    out.push_str(&format!("{}}}\n", ind));
                } else {
                    out.push_str(&format!("{}}} else {{\n", ind));
                    let saved2 = var_types.len();
                    emit_rust_stmts(
                        spec, ap, ret_ty, branches, else_body, var_types, in_tx, in_comp,
                        &inner_ind, out,
                    );
                    var_types.truncate(saved2);
                    out.push_str(&format!("{}}}\n", ind));
                }
            }
            StmtKind::Tx { label, locks, body } => {
                let tx_name = label.as_deref().unwrap_or("tx");
                out.push_str(&format!(
                    "{}let __tx_res: Result<(), TxError> = async {{\n\
                     {}    let mut tx = self.tx.begin_tx(ctx, \"{}\").await?;\n\
                     {}    let __body_res: Result<(), TxError> = async {{\n",
                    ind, ind, tx_name, ind
                ));
                let inner_ind = format!("{}        ", ind);
                for l in locks {
                    if let Some((_, rvar, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == l)
                    {
                        out.push_str(&format!(
                            "{}tx.lock_{}(ctx, &{}.id).await?;\n",
                            inner_ind,
                            to_snake(rname),
                            rvar
                        ));
                    } else if spec.resources.iter().any(|r| &r.name == l) {
                        out.push_str(&format!(
                            "{}tx.lock_{}_table(ctx).await?;\n",
                            inner_ind,
                            to_snake(l)
                        ));
                    }
                }
                let saved_tx = var_types.len();
                emit_rust_stmts(
                    spec, ap, ret_ty, branches, body, var_types, true, in_comp, &inner_ind, out,
                );
                var_types.truncate(saved_tx);
                out.push_str(&format!(
                    "{}Ok(())\n\
                     {}    }}.await;\n\
                     {}    match __body_res {{\n\
                     {}        Ok(()) => tx.commit(ctx).await,\n\
                     {}        Err(e) => {{ let _ = tx.rollback(ctx).await; Err(e) }}\n\
                     {}    }}\n\
                     {}}}.await;\n\
                     {}if let Err(err) = __tx_res {{\n",
                    inner_ind, ind, ind, ind, ind, ind, ind, ind
                ));
                out.push_str(&format!("{}    match err {{\n", ind));
                if has_cc {
                    out.push_str(&format!(
                        "{}        TxError::ConcurrencyConflict(e) => return {}Result::with_err({}Outcome::ConcurrencyConflict, Some(e)),\n",
                        ind, ap, ap
                    ));
                }
                if has_rv {
                    out.push_str(&format!(
                        "{}        TxError::RuleViolation(e) => return {}Result::with_err({}Outcome::RuleViolation, Some(e)),\n",
                        ind, ap, ap
                    ));
                }
                out.push_str(&format!(
                    "{}        other => return {}Result::with_err({}Outcome::ResourceUnavailable, Some(format!(\"{{:?}}\", other))),\n",
                    ind, ap, ap
                ));
                out.push_str(&format!("{}    }}\n{}}}\n", ind, ind));
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_rust_parallel_call_batch(
    spec: &Spec,
    ap: &str,
    ret_ty: Option<&ValueType>,
    branches: &[Branch],
    batch: &[Stmt],
    var_types: &mut Vec<(String, String, ValueType, bool)>,
    ind: &str,
    out: &mut String,
) {
    out.push_str(&format!(
        "{}// Auto-parallelized batch of {} independent async calls via tokio::join!\n",
        ind,
        batch.len()
    ));

    let res_names: Vec<String> = (0..batch.len()).map(|i| format!("par_res_{}", i)).collect();
    out.push_str(&format!("{}let ({}) = {{\n", ind, res_names.join(", ")));

    // Re-borrow any &mut resource variables as shared `&` refs so concurrent futures can read them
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
            StmtKind::Call {
                callee,
                args,
                retries,
                ..
            }
            | StmtKind::LetCall {
                callee,
                args,
                retries,
                ..
            } => (callee, args, *retries),
            _ => unreachable!(),
        };
        let cp = to_pascal(callee);
        let csn = to_snake(callee);
        let callee_act = spec.actions.iter().find(|a| a.name == *callee);
        let call_args = build_rust_call_args_shared(callee_act, args, var_types, spec);

        out.push_str(&format!("{}    let fut_{} = async {{\n", ind, bi));
        out.push_str(&format!("{}        let mut last_res = None;\n", ind));
        out.push_str(&format!("{}        for _attempt in 0..={} {{\n", ind, retries));
        out.push_str(&format!(
            "{}            let r = self.clients.call_{}({}).await;\n",
            ind, csn, call_args
        ));
        out.push_str(&format!(
            "{}            let ok = r.outcome == {}Outcome::Ok;\n\
             {}            last_res = Some(r);\n\
             {}            if ok {{ break; }}\n\
             {}        }}\n\
             {}        last_res.unwrap()\n\
             {}    }};\n",
            ind, cp, ind, ind, ind, ind, ind
        ));
    }

    let futs: Vec<String> = (0..batch.len()).map(|i| format!("fut_{}", i)).collect();
    out.push_str(&format!("{}    tokio::join!({})\n{}}};\n", ind, futs.join(", "), ind));

    // Process outcomes in deterministic spec order
    for (bi, st) in batch.iter().enumerate() {
        let rname = &res_names[bi];
        match &st.kind {
            StmtKind::LetCall {
                var_name,
                callee,
                best_effort,
                ..
            } => {
                let cp = to_pascal(callee);
                let rvar = to_snake(var_name);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let c_ret = callee_act
                    .and_then(|a| a.return_type.clone())
                    .unwrap_or(ValueType::Int);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                if !is_be {
                    out.push_str(&format!(
                        "{}if {}.outcome != {}Outcome::Ok {{\n",
                        ind, rname, cp
                    ));
                    emit_rust_call_failure_dispatch(
                        spec,
                        ap,
                        &cp,
                        callee_act,
                        ret_ty,
                        branches,
                        var_types,
                        false,
                        rname,
                        &format!("{}    ", ind),
                        out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
                out.push_str(&format!(
                    "{}let mut {} = {}.value.unwrap_or_else(|| {});\n",
                    ind,
                    rvar,
                    rname,
                    rust_zero_expr(&c_ret, true)
                ));
                var_types.push((var_name.clone(), rvar, c_ret, false));
            }
            StmtKind::Call {
                callee,
                best_effort,
                ..
            } => {
                let cp = to_pascal(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let is_be = *best_effort || callee_act.is_some_and(|a| a.best_effort);
                if !is_be {
                    out.push_str(&format!(
                        "{}if {}.outcome != {}Outcome::Ok {{\n",
                        ind, rname, cp
                    ));
                    emit_rust_call_failure_dispatch(
                        spec,
                        ap,
                        &cp,
                        callee_act,
                        ret_ty,
                        branches,
                        var_types,
                        false,
                        rname,
                        &format!("{}    ", ind),
                        out,
                    );
                    out.push_str(&format!("{}}}\n", ind));
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_rust_call_failure_dispatch(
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
            "{}return {}Result::with_err({}Outcome::ResourceUnavailable, {}.err);\n",
            ind, ap, ap, res_ident
        ));
        return;
    }

    out.push_str(&format!("{}match {}.outcome {{\n", ind, res_ident));
    for (cat, caller_br) in matched {
        let cat_pascal = to_pascal(cat.as_str());
        out.push_str(&format!(
            "{}    {}Outcome::{} => {{\n",
            ind, callee_pascal, cat_pascal
        ));
        if !in_comp && !caller_br.body.is_empty() {
            let mut comp_vars = var_types.to_vec();
            let comp_ind = format!("{}        ", ind);
            emit_rust_stmts(
                spec,
                ap,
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
            "{}        return {}Result::with_err({}Outcome::{}, {}.err);\n{}    }}\n",
            ind, ap, ap, cat_pascal, res_ident, ind
        ));
    }
    out.push_str(&format!(
        "{}    _ => return {}Result::with_err({}Outcome::ResourceUnavailable, {}.err),\n{}}}\n",
        ind, ap, ap, res_ident, ind
    ));
}

fn emit_rust_event_stmts(
    spec: &Spec,
    stmts: &[Stmt],
    var_types: &mut Vec<(String, String, ValueType, bool)>,
    in_tx: bool,
    ind: &str,
    out: &mut String,
) {
    for st in stmts {
        match &st.kind {
            StmtKind::Call {
                callee,
                args,
                retries,
                ..
            } => {
                let cp = to_pascal(callee);
                let csn = to_snake(callee);
                let callee_act = spec.actions.iter().find(|a| a.name == *callee);
                let call_args = build_rust_call_args(callee_act, args, var_types, spec);
                out.push_str(&format!(
                    "{}for _attempt in 0..={} {{\n\
                     {}    let call_res = self.clients.call_{}({}).await;\n\
                     {}    if call_res.outcome == {}Outcome::Ok {{ break; }}\n\
                     {}}}\n",
                    ind, retries, ind, csn, call_args, ind, cp, ind
                ));
            }
            StmtKind::Spawn { event_name, args, .. } => {
                let payload = if args.is_empty() {
                    "String::new()".to_string()
                } else {
                    format!(
                        "format!(\"{{:?}}\", {})",
                        emit_rust_expr(&args[0], var_types, spec)
                    )
                };
                if in_tx {
                    out.push_str(&format!(
                        "{}tx.enqueue_outbox(ctx, \"{}\", {}).await?;\n",
                        ind, event_name, payload
                    ));
                } else {
                    out.push_str(&format!(
                        "{}let _ = self.events.publish(ctx, \"{}\", {}).await;\n",
                        ind, event_name, payload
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
                out.push_str(&format!(
                    "{}{}.{} = {};\n",
                    ind,
                    rvar,
                    to_snake(field_name),
                    val_rs
                ));
                if in_tx {
                    if let Some((_, _, ValueType::Resource { name: rname, .. }, is_ref)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == target_name)
                    {
                        let arg = if *is_ref {
                            format!("&*{}", rvar)
                        } else {
                            format!("&{}", rvar)
                        };
                        out.push_str(&format!(
                            "{}tx.save_{}(ctx, {}).await?;\n",
                            ind,
                            to_snake(rname),
                            arg
                        ));
                    }
                }
            }
            StmtKind::Tx { label, locks, body } => {
                let tx_name = label.as_deref().unwrap_or("tx");
                out.push_str(&format!(
                    "{}let mut tx = self.tx.begin_tx(ctx, \"{}\").await?;\n\
                     {}let __ev_tx_res: Result<(), TxError> = async {{\n",
                    ind, tx_name, ind
                ));
                let inner_ind = format!("{}    ", ind);
                for l in locks {
                    if let Some((_, rvar, ValueType::Resource { name: rname, .. }, _)) =
                        var_types.iter().rev().find(|(n, _, _, _)| n == l)
                    {
                        out.push_str(&format!(
                            "{}tx.lock_{}(ctx, &{}.id).await?;\n",
                            inner_ind,
                            to_snake(rname),
                            rvar
                        ));
                    }
                }
                let saved = var_types.len();
                emit_rust_event_stmts(spec, body, var_types, true, &inner_ind, out);
                var_types.truncate(saved);
                out.push_str(&format!(
                    "{}Ok(())\n\
                     {}}}.await;\n\
                     {}match __ev_tx_res {{\n\
                     {}    Ok(()) => tx.commit(ctx).await?,\n\
                     {}    Err(e) => {{ let _ = tx.rollback(ctx).await; return Err(e); }}\n\
                     {}}}\n",
                    inner_ind, ind, ind, ind, ind, ind
                ));
            }
            _ => {}
        }
    }
}

fn build_rust_query_args(
    spec: &Spec,
    res_name: &str,
    filter_cols: &[String],
    filter_values: &[Option<Expr>],
    var_types: &[(String, String, ValueType, bool)],
) -> String {
    let mut parts = vec!["ctx".to_string()];
    let res = spec.resources.iter().find(|r| r.name == res_name);
    for (i, col) in filter_cols.iter().enumerate() {
        if let Some(expr) = filter_values.get(i).and_then(|o| o.as_ref()) {
            let mut v = emit_rust_expr(expr, var_types, spec);
            if col == "state" && res.is_some_and(|r| !r.states.is_empty()) {
                v = format!("Some({})", v);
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
                        v = format!("&{}.id", v);
                    }
                }
            }
            parts.push(v);
        } else {
            let (_, zero) = query_col_rust_type(spec, res_name, col);
            parts.push(zero);
        }
    }
    parts.join(", ")
}

fn build_rust_call_args_inner(
    callee: Option<&ActionDecl>,
    args: &[Expr],
    var_types: &[(String, String, ValueType, bool)],
    spec: &Spec,
    already_shared_ref: bool,
) -> String {
    let mut parts = vec!["ctx".to_string()];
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
                            if is_ref {
                                v = format!("&*{}", v);
                            } else {
                                v = format!("&{}", v);
                            }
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

fn build_rust_call_args(
    callee: Option<&ActionDecl>,
    args: &[Expr],
    var_types: &[(String, String, ValueType, bool)],
    spec: &Spec,
) -> String {
    build_rust_call_args_inner(callee, args, var_types, spec, false)
}

fn build_rust_call_args_shared(
    callee: Option<&ActionDecl>,
    args: &[Expr],
    var_types: &[(String, String, ValueType, bool)],
    spec: &Spec,
) -> String {
    build_rust_call_args_inner(callee, args, var_types, spec, true)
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
                return format!(
                    "{}State::{}",
                    to_pascal(&rr.name),
                    to_pascal(&rr.states[*si])
                );
            }
            if let Some((_, rv, _, _)) = var_types.iter().rev().find(|(n, _, _, _)| n == name) {
                return rv.clone();
            }
            to_snake(name)
        }
        ExprKind::Field { target, field, .. } => {
            let t = emit_rust_expr(target, var_types, spec);
            format!("{}.{}", t, to_snake(field))
        }
        ExprKind::Unary { op, operand } => {
            let inner = emit_rust_expr(operand, var_types, spec);
            match op {
                UnaryOp::Not => format!("!({})", inner),
                UnaryOp::Neg => format!("-({})", inner),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = emit_rust_expr(lhs, var_types, spec);
            let r = emit_rust_expr(rhs, var_types, spec);
            emit_binop(op, &l, &r)
        }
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

/* ==================== 7. src/tests.rs ==================== */

fn gen_tests_rs(spec: &Spec) -> String {
    let mut out = String::new();
    out.push_str("// Code generated by bspec-rs compiler. DO NOT EDIT.\n");
    out.push_str("use crate::types::*;\n\n");

    out.push_str("#[test]\nfn test_compiled_resource_defaults() {\n");
    for r in &spec.resources {
        let rp = to_pascal(&r.name);
        out.push_str(&format!("    let item = {}::default();\n", rp));
        for f in &r.fields {
            if f.is_pii {
                out.push_str(
                    "    assert!(format!(\"{:?}\", item).contains(\"[REDACTED]\"));\n",
                );
                break;
            }
        }
        out.push_str("    let _ = item;\n");
    }
    out.push_str("}\n\n");

    if !spec.groups.is_empty() {
        out.push_str("#[test]\nfn test_group_hierarchy() {\n");
        for (ci, cg) in spec.groups.iter().enumerate() {
            for (ai, ag) in spec.groups.iter().enumerate() {
                if spec.group_closure[ci][ai] {
                    out.push_str(&format!(
                        "    assert!(Group::{}.implies(Group::{}));\n",
                        to_pascal(&cg.name),
                        to_pascal(&ag.name)
                    ));
                }
            }
        }
        out.push_str("}\n");
    }

    out
}
