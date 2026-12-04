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
    if out.is_empty() || out.chars().next().unwrap().is_ascii_digit() || is_zig_keyword_or_prim(&out) {
        format!("bspec_{}", out)
    } else {
        out
    }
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
            | "SystemUrls"
            | "TxFail"
            | "SERVICE_NAME"
            | "SPEC_EVENT_QUEUES"
    )
}

/// Struct field identifier in Zig (escapes keywords/primitives and reserved resource methods).
pub fn zig_struct_field(s: &str) -> String {
    let raw = to_snake_raw(s);
    if is_zig_keyword_or_prim(&raw)
        || matches!(raw.as_str(), "format" | "validate" | "from_row" | "fromRow" | "write_json" | "writeJson" | "from_json_obj" | "fromJsonObj")
    {
        format!("@\"{}\"", raw)
    } else {
        raw
    }
}

/// System URL struct field identifier in Zig.
pub fn zig_sys_field(s: &str) -> String {
    let raw = to_snake_raw(s);
    if is_zig_keyword_or_prim(&raw) || matches!(raw.as_str(), "default_base" | "fromEnv") {
        format!("@\"{}\"", raw)
    } else {
        raw
    }
}

/// Enum member identifier in Zig.
pub fn zig_enum_member(s: &str) -> String {
    let raw = to_pascal_raw(s);
    if is_zig_keyword_or_prim(&raw)
        || matches!(raw.as_str(), "implies" | "fromName" | "asStr" | "fromDb" | "parent" | "matches" | "httpStatus")
    {
        format!("@\"{}\"", raw)
    } else {
        raw
    }
}

/// Action/event/relation method suffix on `Runtime`.
/// For qualified names like `Sys.Act`, encodes the dot distinctly from `_` when needed via `to_snake_raw`
/// and callers can disambiguate by index if two names normalize identically.
pub fn fn_slug(name: &str) -> String {
    if let Some((sys, item)) = name.split_once('.') {
        format!("{}__{}", to_snake_raw(sys), to_snake_raw(item))
    } else {
        to_snake_raw(name)
    }
}

pub fn to_screaming(s: &str) -> String {
    fn_slug(s).to_ascii_uppercase()
}

/// Raw SQL snake_case identifier (without quotes).
pub fn sql_raw_ident(s: &str) -> String {
    to_snake_raw(s).replace('"', "\"\"")
}

/// Double-quoted SQL identifier for `schema.sql` DDL (`"order"`, `"limit"`, `"user"`, etc.).
pub fn sql_ddl_quote(s: &str) -> String {
    format!("\"{}\"", sql_raw_ident(s))
}

/// Double-quoted SQL identifier escaped for embedding inside a Zig string literal (`\"order\"`).
pub fn sql_zig_quote(s: &str) -> String {
    format!("\\\"{}\\\"", sql_raw_ident(s))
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

/// Filters user-declared fields on a resource so built-in `id`, `version`, and (when stateful) `state`
/// columns/fields are never duplicated.
pub fn resource_user_fields(r: &ResourceDecl) -> Vec<&FieldDecl> {
    let has_states = !r.states.is_empty();
    let mut seen_cols = HashSet::new();
    let mut out = Vec::new();
    for f in &r.fields {
        let col = sql_raw_ident(&f.name);
        if col == "id" || col == "version" || (has_states && col == "state") {
            continue;
        }
        if seen_cols.insert(col) {
            out.push(f);
        }
    }
    out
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
    let _ = (spec, r);
    match ty {
        ValueType::Int => "i64".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::State { res_idx } => format!("{}State", res_type_ident(spec, &spec.resources[*res_idx].name)),
        ValueType::Key | ValueType::Actor | ValueType::Resource { .. } | ValueType::Unknown => {
            "[]const u8".to_string()
        }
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
            format!("{}State.{}", res_type_ident(spec, &r.name), zig_enum_member(def))
        }
        ValueType::Resource { name, .. } if struct_for_res => format!("{}{{}}", res_type_ident(spec, name)),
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
            format!("{}State.{}", res_type_ident(spec, &r.name), zig_enum_member(def))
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
