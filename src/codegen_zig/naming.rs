use std::collections::HashSet;

use crate::ast::*;

pub fn sanitize_pkg(s: &str) -> String {
    let mut out = String::new();
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        } else if ch == '-' || ch == '.' {
            out.push('_');
        }
    }
    if out.is_empty()
        || out.chars().next().unwrap().is_ascii_digit()
        || is_zig_keyword_or_prim(&out)
    {
        format!("bspec_{}", out)
    } else {
        out
    }
}

/// Caps a PostgreSQL identifier at 63 bytes (`NAMEDATALEN - 1`) using deterministic 64-bit FNV-1a.
pub fn cap_pg_ident(raw: &str) -> String {
    if raw.len() <= 63 {
        raw.to_string()
    } else {
        let mut hash: u64 = 0xcbf29ce484222325;
        for &b in raw.as_bytes() {
            hash ^= b as u64;
            hash = hash.wrapping_mul(0x100000001b3);
        }
        let mut cut = 46;
        while !raw.is_char_boundary(cut) {
            cut -= 1;
        }
        format!("{}_{:016x}", &raw[..cut], hash)
    }
}

/// Capped PostgreSQL `CHECK` constraint name for a stateful resource's `"state"` column.
pub fn state_check_sql_name(tbl_raw: &str) -> String {
    cap_pg_ident(&format!("{}_state_check", tbl_raw))
}

/// Capped PostgreSQL index name (`idx_<table>_<cols>` or `uidx_<table>_<cols>`).
pub fn idx_sql_name(tbl_raw: &str, resolved_cols: &[String], is_unique: bool) -> String {
    let prefix = if is_unique { "uidx" } else { "idx" };
    cap_pg_ident(&format!("{}_{}_{}", prefix, tbl_raw, resolved_cols.join("_")))
}

pub fn to_pascal_raw(s: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in s.chars() {
        if ch == '_' || ch == '.' || ch == '-' || ch == ' ' {
            cap = true;
        } else if ch.is_ascii_alphanumeric() {
            if cap {
                out.push(ch.to_ascii_uppercase());
                cap = false;
            } else {
                out.push(ch);
            }
        }
    }
    if out.is_empty() {
        "Item".to_string()
    } else if out.chars().next().unwrap().is_ascii_digit() {
        format!("N{}", out)
    } else {
        out
    }
}

pub fn to_pascal(s: &str) -> String {
    let raw = to_pascal_raw(s);
    if is_zig_keyword_or_prim(&raw) || is_app_top_level_reserved(&raw) {
        format!("@\"{}\"", raw)
    } else {
        raw
    }
}

/// Converts a declaration name (action/event/resource) into a unique, collision-free PascalCase identifier.
pub fn unique_pascal(s: &str, used: &mut HashSet<String>) -> String {
    let base = to_pascal_raw(s);
    let mut candidate = base.clone();
    let mut suffix = 2usize;
    while !used.insert(candidate.clone()) {
        candidate = format!("{}_{}", base, suffix);
        suffix += 1;
    }
    if is_zig_keyword_or_prim(&candidate) || is_app_top_level_reserved(&candidate) {
        format!("@\"{}\"", candidate)
    } else {
        candidate
    }
}

pub fn to_snake_raw(s: &str) -> String {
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
        } else if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        }
    }
    if out.is_empty() {
        "item".to_string()
    } else if out.chars().next().unwrap().is_ascii_digit() {
        format!("n_{}", out)
    } else {
        out
    }
}

fn unique_snake(base: &str, used: &mut HashSet<String>) -> String {
    let mut candidate = base.to_string();
    let mut suffix = 2usize;
    while !used.insert(candidate.clone()) {
        candidate = format!("{}_{}", base, suffix);
        suffix += 1;
    }
    candidate
}

pub fn is_zig_int_prim(s: &str) -> bool {
    if let Some(digits) = s.strip_prefix('i').or_else(|| s.strip_prefix('u')) {
        !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit())
    } else {
        false
    }
}

pub fn is_zig_keyword_or_prim(s: &str) -> bool {
    if is_zig_int_prim(s) {
        return true;
    }
    matches!(
        s,
        "addrspace"
            | "align"
            | "allowzero"
            | "and"
            | "anyerror"
            | "anyframe"
            | "anyopaque"
            | "anytype"
            | "asm"
            | "async"
            | "await"
            | "bool"
            | "break"
            | "c_char"
            | "c_int"
            | "c_long"
            | "c_longdouble"
            | "c_longlong"
            | "c_short"
            | "c_uint"
            | "c_ulong"
            | "c_ulonglong"
            | "c_ushort"
            | "callconv"
            | "catch"
            | "comptime"
            | "comptime_float"
            | "comptime_int"
            | "const"
            | "continue"
            | "defer"
            | "else"
            | "enum"
            | "errdefer"
            | "error"
            | "export"
            | "extern"
            | "f16"
            | "f32"
            | "f64"
            | "f80"
            | "f128"
            | "false"
            | "fn"
            | "for"
            | "if"
            | "inline"
            | "isize"
            | "linksection"
            | "noalias"
            | "noinline"
            | "noreturn"
            | "nosuspend"
            | "null"
            | "opaque"
            | "or"
            | "orelse"
            | "packed"
            | "pub"
            | "resume"
            | "return"
            | "struct"
            | "suspend"
            | "switch"
            | "test"
            | "threadlocal"
            | "true"
            | "try"
            | "type"
            | "undefined"
            | "union"
            | "unreachable"
            | "usize"
            | "var"
            | "void"
            | "volatile"
            | "while"
    )
}

fn is_app_top_level_reserved(s: &str) -> bool {
    matches!(
        s,
        "std"
            | "Io"
            | "Allocator"
            | "pg"
            | "amqp"
            | "oidc"
            | "Group"
            | "Runtime"
            | "Metrics"
            | "TraceCtx"
            | "IdempClaim"
            | "SystemUrls"
            | "TxFail"
            | "SERVICE_NAME"
            | "SPEC_EVENT_QUEUES"
    )
}

fn is_struct_method_reserved(s: &str) -> bool {
    matches!(
        s,
        "format"
            | "validate"
            | "from_row"
            | "fromRow"
            | "write_json"
            | "writeJson"
            | "from_json_obj"
            | "fromJsonObj"
            | "clone_to_arena"
            | "cloneToArena"
    )
}

fn is_enum_method_reserved(s: &str) -> bool {
    matches!(
        s,
        "implies" | "fromName" | "asStr" | "fromDb" | "parent" | "matches" | "httpStatus" | "fromStr"
    )
}

pub fn escape_zig_struct_ident(raw: &str) -> String {
    if is_zig_keyword_or_prim(raw) || is_struct_method_reserved(raw) {
        format!("@\"{}\"", raw)
    } else {
        raw.to_string()
    }
}

/// Fallback struct/variable identifier in Zig (escapes keywords/primitives and reserved resource methods).
pub fn zig_struct_field(s: &str) -> String {
    escape_zig_struct_ident(&to_snake_raw(s))
}

/// Collision-free enum member helper within a single Zig enum.
pub fn unique_enum_member(s: &str, used: &mut HashSet<String>) -> String {
    let base = to_pascal_raw(s);
    let mut candidate = base.clone();
    let mut suffix = 2usize;
    while is_enum_method_reserved(&candidate) || !used.insert(candidate.clone()) {
        candidate = format!("{}_{}", base, suffix);
        suffix += 1;
    }
    if is_zig_keyword_or_prim(&candidate) {
        format!("@\"{}\"", candidate)
    } else {
        candidate
    }
}

pub fn group_enum_member(spec: &Spec, group_name: &str) -> String {
    let mut used = HashSet::new();
    for g in &spec.groups {
        let m = unique_enum_member(&g.name, &mut used);
        if g.name == group_name {
            return m;
        }
    }
    unique_enum_member(group_name, &mut used)
}

pub fn state_enum_member(r: &ResourceDecl, state_name: &str) -> String {
    let mut used = HashSet::new();
    for st in &r.states {
        let m = unique_enum_member(st, &mut used);
        if st == state_name {
            return m;
        }
    }
    unique_enum_member(state_name, &mut used)
}

pub fn resolve_action_outcomes(act: &ActionDecl) -> Vec<(ErrorCategory, String)> {
    let builtins = [
        ErrorCategory::Ok,
        ErrorCategory::Unauthorized,
        ErrorCategory::InvalidState,
        ErrorCategory::RuleViolation,
        ErrorCategory::ResourceUnavailable,
        ErrorCategory::Timeout,
        ErrorCategory::NotFound,
        ErrorCategory::ConcurrencyConflict,
        ErrorCategory::DuplicateRequest,
    ];
    let mut seen_cats = HashSet::new();
    let mut used_zig = HashSet::new();
    let mut out = Vec::new();

    for b in builtins {
        let cname = b.as_str().to_string();
        if seen_cats.insert(cname.clone()) {
            let zm = unique_enum_member(&cname, &mut used_zig);
            out.push((b, zm));
        }
    }
    for br in &act.branches {
        let cname = br.category.as_str().to_string();
        if seen_cats.insert(cname.clone()) {
            let zm = unique_enum_member(&cname, &mut used_zig);
            out.push((br.category.clone(), zm));
        }
    }
    for df in &act.declared_faults {
        if seen_cats.insert(df.clone()) {
            let zm = unique_enum_member(df, &mut used_zig);
            out.push((ErrorCategory::Fault(df.clone()), zm));
        }
    }
    out
}

pub fn outcome_enum_member(act: &ActionDecl, cat_name: &str) -> String {
    for (cat, zm) in resolve_action_outcomes(act) {
        if cat.as_str() == cat_name {
            return zm;
        }
    }
    let mut used = HashSet::new();
    unique_enum_member(cat_name, &mut used)
}

/// Raw slug for a single name (`Sys.Act` -> `sys__act`).
pub fn fn_slug_raw(name: &str) -> String {
    if let Some((sys, item)) = name.split_once('.') {
        format!("{}__{}", to_snake_raw(sys), to_snake_raw(item))
    } else {
        to_snake_raw(name)
    }
}

/// Collision-free action method/metric slug across `spec.actions`.
pub fn act_fn_slug(spec: &Spec, act_name: &str) -> String {
    let mut used = HashSet::new();
    for a in &spec.actions {
        let s = unique_snake(&fn_slug_raw(&a.name), &mut used);
        if a.name == act_name {
            return s;
        }
    }
    fn_slug_raw(act_name)
}

/// Collision-free event handler slug across `spec.events`.
pub fn ev_fn_slug(spec: &Spec, ev_name: &str) -> String {
    let mut used = HashSet::new();
    for e in &spec.events {
        let s = unique_snake(&fn_slug_raw(&e.name), &mut used);
        if e.name == ev_name {
            return s;
        }
    }
    fn_slug_raw(ev_name)
}

/// Collision-free relation helper/table slug across `spec.relations`.
pub fn rel_fn_slug(spec: &Spec, rel_name: &str) -> String {
    let mut used = HashSet::new();
    for rel in &spec.relations {
        let s = unique_snake(&fn_slug_raw(&rel.name), &mut used);
        if rel.name == rel_name {
            return s;
        }
    }
    fn_slug_raw(rel_name)
}

/// Capped PostgreSQL table name (`rel_<slug>`) for a declared `relation`.
pub fn rel_sql_table(spec: &Spec, rel_name: &str) -> String {
    cap_pg_ident(&format!("rel_{}", rel_fn_slug(spec, rel_name)))
}

/// Collision-free `SYSTEM_<IDENT>` suffix across `spec.systems`.
pub fn sys_screaming_ident(spec: &Spec, sys_name: &str) -> String {
    let mut used = HashSet::new();
    for s in &spec.systems {
        let base = fn_slug_raw(&s.name).to_ascii_uppercase();
        let mut cand = base.clone();
        let mut suffix = 2usize;
        while !used.insert(cand.clone()) {
            cand = format!("{}_{}", base, suffix);
            suffix += 1;
        }
        if s.name == sys_name {
            return cand;
        }
    }
    fn_slug_raw(sys_name).to_ascii_uppercase()
}

/// Collision-free `SystemUrls.<field>` identifier across `spec.systems`.
pub fn sys_url_field(spec: &Spec, sys_name: &str) -> String {
    let mut used = HashSet::new();
    used.insert("default_base".to_string());
    used.insert("fromEnv".to_string());
    for s in &spec.systems {
        let cand = unique_snake(&to_snake_raw(&s.name), &mut used);
        if s.name == sys_name {
            return if is_zig_keyword_or_prim(&cand) {
                format!("@\"{}\"", cand)
            } else {
                cand
            };
        }
    }
    let raw = to_snake_raw(sys_name);
    if is_zig_keyword_or_prim(&raw) {
        format!("@\"{}\"", raw)
    } else {
        raw
    }
}

/// Raw SQL snake_case identifier (without quotes).
pub fn sql_raw_ident(s: &str) -> String {
    to_snake_raw(s).replace('"', "\"\"")
}

/// Collision-free raw SQL table name (and `load_<slug>` suffix) across `spec.resources`.
pub fn res_sql_table(spec: &Spec, res_name: &str) -> String {
    let mut used = HashSet::new();
    // Reserve system tables so a user resource named `OutboxEvents` or `IdempotencyKeys` never collides!
    used.insert("idempotency_keys".to_string());
    used.insert("outbox_events".to_string());
    for r in &spec.resources {
        let cand = unique_snake(&sql_raw_ident(&r.name), &mut used);
        if r.name == res_name {
            return cand;
        }
    }
    sql_raw_ident(res_name)
}

pub fn res_sql_ddl_quote(spec: &Spec, res_name: &str) -> String {
    format!("\"{}\"", res_sql_table(spec, res_name))
}

pub fn res_sql_zig_quote(spec: &Spec, res_name: &str) -> String {
    format!("\\\"{}\\\"", res_sql_table(spec, res_name))
}

/// Escapes an arbitrary string for embedding inside a Zig string literal `"..."`.
pub fn zig_str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(b as char),
            _ => out.push_str(&format!("\\x{:02x}", b)),
        }
    }
    out.push('"');
    out
}

#[derive(Debug, Clone)]
pub struct ResolvedField<'a> {
    pub decl: &'a FieldDecl,
    pub sql_col: String,
    pub zig_field: String,
}

impl<'a> ResolvedField<'a> {
    pub fn sql_ddl_quote(&self) -> String {
        format!("\"{}\"", self.sql_col)
    }

    pub fn sql_zig_quote(&self) -> String {
        format!("\\\"{}\\\"", self.sql_col)
    }
}

/// Resolves all user-declared fields on `r` with collision-free SQL column and Zig struct field names.
/// Preserves coexisting `fooBar` and `foo_bar` fields (`foo_bar`, `foo_bar_2`) and maps user fields
/// named `id` or `version` (e.g. `id: int`, `version: bool`) to `f_id` / `f_version` so internal
/// row identity (`id: []const u8`) and optimistic locking (`version: i64`) never collide.
pub fn resolve_resource_fields(r: &ResourceDecl) -> Vec<ResolvedField<'_>> {
    let has_states = !r.states.is_empty();
    let mut used_raw = HashSet::new();
    used_raw.insert("id".to_string());
    used_raw.insert("version".to_string());
    if has_states {
        used_raw.insert("state".to_string());
    }

    let mut out = Vec::new();
    for f in &r.fields {
        if has_states && f.name == "state" {
            continue;
        }
        let raw_base = sql_raw_ident(&f.name);
        let preferred = if raw_base == "id"
            || raw_base == "version"
            || (has_states && raw_base == "state")
        {
            format!("f_{}", raw_base)
        } else {
            raw_base
        };
        let sql_col = unique_snake(&preferred, &mut used_raw);
        let zig_field = escape_zig_struct_ident(&sql_col);
        out.push(ResolvedField {
            decl: f,
            sql_col,
            zig_field,
        });
    }
    out
}

pub fn find_resource_field<'a>(r: &'a ResourceDecl, bspec_name: &str) -> Option<ResolvedField<'a>> {
    resolve_resource_fields(r)
        .into_iter()
        .find(|rf| rf.decl.name == bspec_name)
}

pub fn res_field_zig_ident(r: &ResourceDecl, bspec_name: &str) -> String {
    if !r.states.is_empty() && bspec_name == "state" {
        return "state".to_string();
    }
    if let Some(rf) = find_resource_field(r, bspec_name) {
        return rf.zig_field;
    }
    zig_struct_field(bspec_name)
}

pub fn res_col_sql_raw(r: &ResourceDecl, bspec_col_name: &str) -> String {
    if !r.states.is_empty() && bspec_col_name == "state" {
        return "state".to_string();
    }
    if let Some(rf) = find_resource_field(r, bspec_col_name) {
        return rf.sql_col;
    }
    sql_raw_ident(bspec_col_name)
}

pub fn res_col_ddl_quote(r: &ResourceDecl, bspec_col_name: &str) -> String {
    format!("\"{}\"", res_col_sql_raw(r, bspec_col_name))
}

pub fn res_col_zig_quote(r: &ResourceDecl, bspec_col_name: &str) -> String {
    format!("\\\"{}\\\"", res_col_sql_raw(r, bspec_col_name))
}

pub fn res_type_ident(spec: &Spec, res_name: &str) -> String {
    let mut used = HashSet::new();
    for r in &spec.resources {
        let id = unique_pascal(&r.name, &mut used);
        if r.name == res_name {
            return id;
        }
    }
    to_pascal(res_name)
}

pub fn act_type_prefix(spec: &Spec, act_name: &str) -> String {
    let mut used = HashSet::new();
    for a in &spec.actions {
        let base = if let Some((sys, item)) = a.name.split_once('.') {
            format!("{}{}", to_pascal_raw(sys), to_pascal_raw(item))
        } else {
            to_pascal_raw(&a.name)
        };
        let mut candidate = base.clone();
        let mut suffix = 2usize;
        while !used.insert(candidate.clone()) {
            candidate = format!("{}_{}", base, suffix);
            suffix += 1;
        }
        if a.name == act_name {
            return candidate;
        }
    }
    to_pascal_raw(act_name)
}

pub fn zig_field_type(spec: &Spec, r: &ResourceDecl, ty: &ValueType) -> String {
    let _ = r;
    match ty {
        ValueType::Int => "i64".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::State { res_idx } => {
            format!("{}State", res_type_ident(spec, &spec.resources[*res_idx].name))
        }
        ValueType::Key | ValueType::Actor | ValueType::Resource { .. } | ValueType::Unknown => {
            "[]const u8".to_string()
        }
        ValueType::List { name, .. } => format!("[]const {}", res_type_ident(spec, name)),
    }
}

pub fn zig_value_type(spec: &Spec, ty: &ValueType, struct_for_res: bool) -> String {
    match ty {
        ValueType::Int => "i64".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::State { res_idx } => {
            format!("{}State", res_type_ident(spec, &spec.resources[*res_idx].name))
        }
        ValueType::Resource { name, .. } if struct_for_res => res_type_ident(spec, name),
        ValueType::List { name, .. } => format!("[]const {}", res_type_ident(spec, name)),
        _ => "[]const u8".to_string(),
    }
}

pub fn zig_param_type(spec: &Spec, ty: &ValueType, mutable_res: bool) -> String {
    match ty {
        ValueType::Int => "i64".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::State { res_idx } => {
            format!("{}State", res_type_ident(spec, &spec.resources[*res_idx].name))
        }
        ValueType::Resource { name, .. } => {
            let rp = res_type_ident(spec, name);
            if mutable_res {
                format!("*{}", rp)
            } else {
                format!("*const {}", rp)
            }
        }
        _ => "[]const u8".to_string(),
    }
}

pub fn zig_zero_expr(spec: &Spec, ty: &ValueType, struct_for_res: bool) -> String {
    match ty {
        ValueType::Int => "0".to_string(),
        ValueType::Bool => "false".to_string(),
        ValueType::State { res_idx } => {
            let r = &spec.resources[*res_idx];
            let def = r.initial_state.as_deref().unwrap_or_else(|| r.states[0].as_str());
            format!(
                "{}State.{}",
                res_type_ident(spec, &r.name),
                state_enum_member(r, def)
            )
        }
        ValueType::Resource { name, .. } if struct_for_res => {
            format!("{}{{}}", res_type_ident(spec, name))
        }
        ValueType::List { .. } => "&.{}".to_string(),
        _ => "\"\"".to_string(),
    }
}

pub fn zig_zero_param(spec: &Spec, ty: &ValueType) -> String {
    match ty {
        ValueType::Int => "0".to_string(),
        ValueType::Bool => "false".to_string(),
        ValueType::State { res_idx } => {
            let r = &spec.resources[*res_idx];
            let def = r.initial_state.as_deref().unwrap_or_else(|| r.states[0].as_str());
            format!(
                "{}State.{}",
                res_type_ident(spec, &r.name),
                state_enum_member(r, def)
            )
        }
        ValueType::Resource { name, .. } => format!("&({}{{}})", res_type_ident(spec, name)),
        _ => "\"\"".to_string(),
    }
}

/// Escapes a Rust string into a valid RFC 8259 JSON string literal `"..."` with zero external crates.
pub fn json_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
