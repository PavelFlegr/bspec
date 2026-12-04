mod yaml;

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::Read as _;
use std::path::Path;

use crate::ast::ErrorCategory;
use crate::validate;
use yaml::{parse_openapi_doc, DocValue, MAX_OPENAPI_BYTES};

const RESERVED_TYPE_AND_ACTOR_NAMES: [&str; 6] = ["int", "bool", "key", "string", "Actor", "actor"];
const MAX_SCHEMA_COMBINATOR_DEPTH: usize = 128;

/// Imports an OpenAPI 3.0 / 3.1 document (JSON or YAML) into a complete,
/// self-contained `.bspec` file with `system <Name>` and `action <Name>.<Op>(...) http <METHOD> "<path>"`.
pub fn import_openapi_to_bspec(spec_path: &Path, system_name: &str) -> Result<String, String> {
    validate_system_name(system_name)?;

    let file = fs::File::open(spec_path)
        .map_err(|e| format!("failed to read '{}': {}", spec_path.display(), e))?;
    let mut raw_bytes = Vec::new();
    file.take((MAX_OPENAPI_BYTES + 1) as u64)
        .read_to_end(&mut raw_bytes)
        .map_err(|e| format!("failed to read '{}': {}", spec_path.display(), e))?;
    if raw_bytes.len() > MAX_OPENAPI_BYTES {
        return Err(format!(
            "failed to read '{}': OpenAPI input exceeds maximum size of {} bytes",
            spec_path.display(),
            MAX_OPENAPI_BYTES
        ));
    }
    let raw = String::from_utf8(raw_bytes)
        .map_err(|e| format!("failed to read '{}': {}", spec_path.display(), e))?;
    let force_json = spec_path
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("json"));
    let doc = parse_openapi_doc(&raw, force_json)
        .map_err(|e| format!("failed to parse OpenAPI '{}': {}", spec_path.display(), e))?;

    render_openapi_doc(&doc, &spec_path.display().to_string(), system_name)
}

fn validate_system_name(system_name: &str) -> Result<(), String> {
    if validate::identifier("system name", system_name).is_err()
        || RESERVED_TYPE_AND_ACTOR_NAMES.contains(&system_name)
    {
        return Err(format!(
            "invalid --system name {:?}: must be a valid bspec identifier and not a keyword or built-in type",
            system_name
        ));
    }
    Ok(())
}

fn sanitize_comment_line(s: &str) -> String {
    s.chars()
        .map(|c| if c == '\r' || c == '\n' || c.is_control() { ' ' } else { c })
        .collect::<String>()
        .trim()
        .to_string()
}

/// Validates an OpenAPI path template and extracts its `{raw_param}` placeholder names in order.
fn validate_and_extract_path_placeholders(path_str: &str) -> Result<Vec<String>, String> {
    if !path_str.starts_with('/') {
        return Err(format!("invalid OpenAPI path {:?}: must start with '/'", path_str));
    }
    if path_str
        .chars()
        .any(|c| c.is_control() || c.is_whitespace() || c == '"' || c == '\\')
    {
        return Err(format!(
            "invalid OpenAPI path {:?}: must not contain quotes, backslashes, whitespace, or control characters",
            path_str
        ));
    }
    let mut placeholders = Vec::new();
    let mut chars = path_str.chars();
    while let Some(ch) = chars.next() {
        if ch == '}' {
            return Err(format!("invalid OpenAPI path {:?}: unmatched '}}'", path_str));
        }
        if ch == '{' {
            let mut name = String::new();
            let mut closed = false;
            for inner in chars.by_ref() {
                if inner == '{' {
                    return Err(format!("invalid OpenAPI path {:?}: nested '{{'", path_str));
                }
                if inner == '}' {
                    closed = true;
                    break;
                }
                name.push(inner);
            }
            if !closed || name.is_empty() {
                return Err(format!(
                    "invalid OpenAPI path {:?}: empty or unclosed '{{...}}' placeholder",
                    path_str
                ));
            }
            placeholders.push(name);
        }
    }
    Ok(placeholders)
}

/// Rewrites `{raw}` placeholders in `path_str` to `{mapped}` using `placeholder_map`.
fn rewrite_path_placeholders(path_str: &str, placeholder_map: &HashMap<String, String>) -> String {
    let mut out = String::with_capacity(path_str.len());
    let mut chars = path_str.chars();
    while let Some(ch) = chars.next() {
        if ch == '{' {
            let mut raw = String::new();
            for inner in chars.by_ref() {
                if inner == '}' {
                    break;
                }
                raw.push(inner);
            }
            let mapped = placeholder_map.get(&raw).map(String::as_str).unwrap_or(&raw);
            out.push('{');
            out.push_str(mapped);
            out.push('}');
        } else {
            out.push(ch);
        }
    }
    out
}

/// Normalizes an HTTP path template into its parameter-erased route shape (`/items/{id}` ->
/// `/items/{}`) so operations with colliding templated paths (`GET /items/{id}` and
/// `GET /items/{item_id}`) can be detected before `sema::check_http_routes` rejects them.
fn normalize_http_route_shape(path_str: &str) -> String {
    let mut out = String::with_capacity(path_str.len());
    let mut chars = path_str.chars();
    while let Some(ch) = chars.next() {
        if ch == '{' {
            for inner in chars.by_ref() {
                if inner == '}' {
                    break;
                }
            }
            out.push_str("{}");
        } else {
            out.push(ch);
        }
    }
    out
}

fn render_openapi_doc<'a>(doc: &'a DocValue, source_label: &str, system_name: &str) -> Result<String, String> {
    let paths = doc
        .get("paths")
        .and_then(|v| v.as_object())
        .ok_or_else(|| "OpenAPI document is missing top-level 'paths' object".to_string())?;

    let mut out = String::new();
    out.push_str(&format!(
        "// Imported from OpenAPI spec '{}' by bspec-rs\n",
        sanitize_comment_line(source_label)
    ));
    if let Some(title) = doc
        .get("info")
        .and_then(|i| i.get("title"))
        .and_then(|t| t.as_str())
    {
        let ver = doc
            .get("info")
            .and_then(|i| i.get("version"))
            .and_then(|v| v.as_str())
            .unwrap_or("1.0");
        out.push_str(&format!(
            "// Service: {} (v{})\n",
            sanitize_comment_line(title),
            sanitize_comment_line(ver)
        ));
    }
    out.push_str(&format!("\nsystem {}\n\n", system_name));

    let http_methods = ["get", "post", "put", "patch", "delete"];
    let mut used_action_names: HashSet<String> = HashSet::new();
    let mut seen_http_routes: HashMap<(String, String), String> = HashMap::new();
    let mut schema_memo: HashMap<usize, Option<&'a str>> = HashMap::new();

    for (path_str, path_item_raw) in paths {
        let path_item = resolve_ref(doc, path_item_raw)?;
        let Some(path_obj) = path_item.as_object() else {
            continue;
        };
        let has_any_http_op = http_methods.iter().any(|m| path_obj.iter().any(|(k, _)| k == m));
        if !has_any_http_op {
            continue;
        }
        let path_placeholders = validate_and_extract_path_placeholders(path_str)?;

        let shared_params = path_obj
            .iter()
            .find(|(k, _)| k == "parameters")
            .and_then(|(_, v)| v.as_array())
            .unwrap_or(&[]);

        for method in http_methods {
            let Some(op_val) = path_item.get(method) else {
                continue;
            };
            let op_resolved = resolve_ref(doc, op_val)?;
            let Some(_) = op_resolved.as_object() else {
                continue;
            };

            let op_name_base = op_resolved
                .get("operationId")
                .and_then(|v| v.as_str())
                .map(|s| sanitize_action_ident(s, system_name))
                .unwrap_or_else(|| sanitize_action_ident(&derive_op_name(method, path_str), system_name));
            let op_name = alloc_unique_action_name(&op_name_base, system_name, &mut used_action_names);

            // Merge path-level and operation-level parameters with operation-level precedence
            // by `(name, in)` (header names compared case-insensitively per OpenAPI/HTTP).
            let mut merged_params: Vec<&DocValue> = Vec::new();
            for sp in shared_params {
                let p_res = resolve_ref(doc, sp)?;
                merged_params.push(p_res);
            }
            if let Some(op_params) = op_resolved.get("parameters").and_then(|v| v.as_array()) {
                for op_p in op_params {
                    let p_res = resolve_ref(doc, op_p)?;
                    if let Some(key) = param_identity_key(p_res) {
                        if let Some(existing) = merged_params
                            .iter_mut()
                            .find(|prev| param_identity_key(prev).as_ref() == Some(&key))
                        {
                            *existing = p_res;
                            continue;
                        }
                    }
                    merged_params.push(p_res);
                }
            }

            let mut params: Vec<(String, String)> = Vec::new();
            let mut used_param_names: HashSet<String> = HashSet::new();
            let mut placeholder_map: HashMap<String, String> = HashMap::new();
            let mut has_idem_header: Option<String> = None;

            // 1. Register path placeholders first so `{param}` in `http_path` gets clean names and
            //    every `{param}` in `path_str` is guaranteed to exist as a non-bool parameter.
            for raw_ph in &path_placeholders {
                if placeholder_map.contains_key(raw_ph) {
                    return Err(format!(
                        "invalid OpenAPI path {:?}: duplicate placeholder '{{{}}}'",
                        path_str, raw_ph
                    ));
                }
                let matched_param = merged_params.iter().copied().find(|p| {
                    p.get("in").and_then(|v| v.as_str()) == Some("path")
                        && p.get("name").and_then(|v| v.as_str()) == Some(raw_ph.as_str())
                });
                let mut bty = matched_param
                    .and_then(|p| p.get("schema"))
                    .map(|s| map_openapi_type(doc, s, &mut schema_memo))
                    .transpose()?
                    .unwrap_or_else(|| "key".to_string());
                // HTTP path parameters in `.bspec` cannot be `bool`.
                if bty == "bool" {
                    bty = "key".to_string();
                }
                let base = sanitize_param_ident(raw_ph, system_name);
                let final_name = alloc_unique_param_name(&base, system_name, &mut used_param_names);
                placeholder_map.insert(raw_ph.clone(), final_name.clone());
                params.push((final_name, bty));
            }

            // 2. Remaining query / header / cookie / extra path parameters.
            for p_resolved in &merged_params {
                let Some(pname_raw) = p_resolved.get("name").and_then(|v| v.as_str()) else {
                    continue;
                };
                let in_loc = p_resolved.get("in").and_then(|v| v.as_str()).unwrap_or("");
                if in_loc == "path" && placeholder_map.contains_key(pname_raw) {
                    continue;
                }
                let bty = p_resolved
                    .get("schema")
                    .map(|s| map_openapi_type(doc, s, &mut schema_memo))
                    .transpose()?
                    .unwrap_or_else(|| "key".to_string());
                let base = sanitize_param_ident(pname_raw, system_name);
                let final_name = alloc_unique_param_name(&base, system_name, &mut used_param_names);
                if in_loc.eq_ignore_ascii_case("header") && pname_raw.eq_ignore_ascii_case("idempotency-key") {
                    has_idem_header = Some(final_name.clone());
                }
                params.push((final_name, bty));
            }

            // 3. JSON `requestBody` properties (deduplicated after sanitization rather than dropped).
            if let Some(req_body) = op_resolved.get("requestBody") {
                let rb = resolve_ref(doc, req_body)?;
                if let Some(schema) = json_media_schema(rb) {
                    let s = resolve_ref(doc, schema)?;
                    if let Some(props) = s.get("properties").and_then(|p| p.as_object()) {
                        for (prop_name, prop_schema) in props {
                            let bty = map_openapi_type(doc, prop_schema, &mut schema_memo)?;
                            let base = sanitize_param_ident(prop_name, system_name);
                            let final_name = alloc_unique_param_name(&base, system_name, &mut used_param_names);
                            params.push((final_name, bty));
                        }
                    }
                }
            }

            // 4. Responses -> return type + outcomes + custom faults.
            let mut ret_type: Option<String> = None;
            let mut has_401 = false;
            let mut has_404 = false;
            let mut has_409 = false;
            let mut faults: Vec<String> = Vec::new();

            if let Some(responses) = op_resolved.get("responses").and_then(|r| r.as_object()) {
                for (code, resp_val) in responses {
                    let resp = resolve_ref(doc, resp_val)?;
                    match code.as_str() {
                        "200" | "201" => {
                            if ret_type.is_none() {
                                if let Some(schema) = json_media_schema(resp) {
                                    let s = resolve_ref(doc, schema)?;
                                    if let Some(t) = extract_schema_primitive(doc, s, &mut schema_memo)? {
                                        match t {
                                            "integer" | "number" => ret_type = Some("int".to_string()),
                                            "boolean" => ret_type = Some("bool".to_string()),
                                            "string" => ret_type = Some("key".to_string()),
                                            _ => {}
                                        }
                                    }
                                }
                            }
                        }
                        "401" | "403" => has_401 = true,
                        "404" => has_404 = true,
                        "409" => has_409 = true,
                        "400" | "422" => {
                            let fname = sanitize_fault_ident(&format!("{}Rejected", op_name), system_name);
                            if !faults.contains(&fname) {
                                faults.push(fname);
                            }
                        }
                        _ => {}
                    }
                }
            }

            let emitted_path = rewrite_path_placeholders(path_str, &placeholder_map);
            let method_upper = method.to_ascii_uppercase();
            let route_shape = normalize_http_route_shape(&emitted_path);
            let param_list: Vec<String> = params
                .iter()
                .map(|(n, ty)| format!("{}: {}", n, ty))
                .collect();
            let ret_clause = ret_type
                .as_ref()
                .map(|t| format!(" -> {}", t))
                .unwrap_or_default();
            let is_idempotent =
                matches!(method, "get" | "put" | "delete") || has_idem_header.is_some();
            let idem_clause = if let Some(ref hk) = has_idem_header {
                format!(" idempotent by({})", hk)
            } else if is_idempotent {
                " idempotent".to_string()
            } else {
                String::new()
            };
            let faults_clause = if faults.is_empty() {
                String::new()
            } else {
                format!(" faults {{ {} }}", faults.join(", "))
            };
            let http_clause = if let Some(prev_op) =
                seen_http_routes.get(&(method_upper.clone(), route_shape.clone()))
            {
                out.push_str(&format!(
                    "// note: omitted duplicate http {} \"{}\" binding (route shape conflicts with {}.{})\n",
                    method_upper, emitted_path, system_name, prev_op
                ));
                String::new()
            } else {
                seen_http_routes.insert((method_upper.clone(), route_shape), op_name.clone());
                format!(" http {} \"{}\"", method_upper, emitted_path)
            };

            out.push_str(&format!(
                "action {}.{}({}){}{}{} timeout 5s{} {{\n",
                system_name,
                op_name,
                param_list.join(", "),
                ret_clause,
                http_clause,
                idem_clause,
                faults_clause
            ));
            if has_401 {
                out.push_str("    on Unauthorized\n");
            }
            if has_404 || !path_placeholders.is_empty() {
                out.push_str("    on NotFound\n");
            }
            if has_409 || has_idem_header.is_some() {
                out.push_str("    on DuplicateRequest\n");
            }
            for f in &faults {
                out.push_str(&format!("    on {}\n", f));
            }
            out.push_str("    on ResourceUnavailable\n");
            out.push_str("    on Timeout\n");
            match ret_type.as_deref() {
                Some("int") => out.push_str("    on Ok {\n        return 0\n    }\n"),
                Some("bool") => out.push_str("    on Ok {\n        return true\n    }\n"),
                Some("key") => {
                    let key_param = params
                        .iter()
                        .find(|(n, ty)| ty == "key" && n == "id")
                        .or_else(|| params.iter().find(|(_, ty)| ty == "key"))
                        .map(|(n, _)| n.as_str());
                    if let Some(kp) = key_param {
                        out.push_str(&format!("    on Ok {{\n        return {}\n    }}\n", kp));
                    } else {
                        out.push_str("    on Ok\n");
                    }
                }
                _ => out.push_str("    on Ok\n"),
            }
            out.push_str("}\n\n");
        }
    }

    Ok(out)
}

fn param_identity_key(param: &DocValue) -> Option<(String, String)> {
    let name = param.get("name")?.as_str()?;
    let loc = param.get("in")?.as_str()?.to_ascii_lowercase();
    let norm_name = if loc == "header" {
        name.to_ascii_lowercase()
    } else {
        name.to_string()
    };
    Some((norm_name, loc))
}

fn json_media_schema(container: &DocValue) -> Option<&DocValue> {
    let content = container.get("content")?.as_object()?;
    if let Some((_, media)) = content.iter().find(|(mt, _)| mt.eq_ignore_ascii_case("application/json")) {
        return media.get("schema");
    }
    content
        .iter()
        .find(|(mt, _)| {
            let lower = mt.to_ascii_lowercase();
            lower.starts_with("application/") && (lower.ends_with("+json") || lower.starts_with("application/json;"))
        })
        .and_then(|(_, media)| media.get("schema"))
}

/// Follows chained local `$ref`s (`#/...`) iteratively, detecting cycles.
fn resolve_ref<'a>(doc: &'a DocValue, mut val: &'a DocValue) -> Result<&'a DocValue, String> {
    let mut visited: HashSet<&'a str> = HashSet::new();
    while let Some(r) = val.get("$ref").and_then(|v| v.as_str()) {
        let Some(ptr) = r.strip_prefix('#') else {
            // External `$ref` cannot be followed locally; return the object as-is.
            break;
        };
        if !visited.insert(r) {
            return Err(format!("cyclic OpenAPI $ref '{}'", r));
        }
        val = doc
            .pointer(ptr)
            .ok_or_else(|| format!("unresolved OpenAPI $ref '{}'", r))?;
    }
    Ok(val)
}

/// Extracts the OpenAPI 3.0 / 3.1 primitive `"type"` (handling 3.1 type arrays such as
/// `["integer", "null"]` as well as `allOf` / `anyOf` / `oneOf` combinators).
/// Tracks active pointer addresses to break recursive combinator cycles without overflowing the
/// stack and memoizes settled schema nodes so diamond DAGs run in linear time.
fn extract_schema_primitive<'a>(
    doc: &'a DocValue,
    schema: &'a DocValue,
    memo: &mut HashMap<usize, Option<&'a str>>,
) -> Result<Option<&'a str>, String> {
    let mut active = HashSet::new();
    let (res, _) = extract_schema_primitive_inner(doc, schema, &mut active, memo)?;
    Ok(res)
}

fn extract_schema_primitive_inner<'a>(
    doc: &'a DocValue,
    schema: &'a DocValue,
    active: &mut HashSet<usize>,
    memo: &mut HashMap<usize, Option<&'a str>>,
) -> Result<(Option<&'a str>, bool), String> {
    let s = resolve_ref(doc, schema)?;
    let addr = s as *const DocValue as usize;
    if let Some(&cached) = memo.get(&addr) {
        return Ok((cached, false));
    }
    if !active.insert(addr) {
        return Ok((None, true));
    }
    if active.len() > MAX_SCHEMA_COMBINATOR_DEPTH {
        active.remove(&addr);
        return Err("OpenAPI schema combinator nesting too deep".to_string());
    }
    if let Some(ty_val) = s.get("type") {
        if let Some(single) = ty_val.as_str() {
            if single != "null" {
                active.remove(&addr);
                memo.insert(addr, Some(single));
                return Ok((Some(single), false));
            }
        } else if let Some(arr) = ty_val.as_array() {
            for item in arr {
                if let Some(name) = item.as_str() {
                    if name != "null" {
                        active.remove(&addr);
                        memo.insert(addr, Some(name));
                        return Ok((Some(name), false));
                    }
                }
            }
        }
    }
    let mut hit_cycle = false;
    for kw in ["allOf", "anyOf", "oneOf"] {
        if let Some(variants) = s.get(kw).and_then(|v| v.as_array()) {
            for variant in variants {
                let v_res = resolve_ref(doc, variant)?;
                if v_res.get("type").and_then(|t| t.as_str()) == Some("null") {
                    continue;
                }
                let (found, cyc) = extract_schema_primitive_inner(doc, v_res, active, memo)?;
                hit_cycle |= cyc;
                if let Some(prim) = found {
                    active.remove(&addr);
                    memo.insert(addr, Some(prim));
                    return Ok((Some(prim), false));
                }
            }
        }
    }
    active.remove(&addr);
    if !hit_cycle || active.is_empty() {
        memo.insert(addr, None);
    }
    Ok((None, hit_cycle))
}

fn map_openapi_type<'a>(
    doc: &'a DocValue,
    schema: &'a DocValue,
    memo: &mut HashMap<usize, Option<&'a str>>,
) -> Result<String, String> {
    Ok(match extract_schema_primitive(doc, schema, memo)? {
        Some("integer") | Some("number") => "int".to_string(),
        Some("boolean") => "bool".to_string(),
        _ => "key".to_string(),
    })
}

fn is_usable_ident(candidate: &str, system_name: &str) -> bool {
    candidate != system_name
        && !RESERVED_TYPE_AND_ACTOR_NAMES.contains(&candidate)
        && validate::identifier("identifier", candidate).is_ok()
}

fn to_pascal_ident(s: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in s.chars() {
        if !ch.is_ascii_alphanumeric() {
            cap = true;
        } else if cap {
            out.push(ch.to_ascii_uppercase());
            cap = false;
        } else {
            out.push(ch);
        }
    }
    if out.is_empty() || out.chars().next().unwrap().is_ascii_digit() {
        format!("Op{}", out)
    } else {
        out
    }
}

fn sanitize_action_ident(raw: &str, system_name: &str) -> String {
    let candidate = to_pascal_ident(raw);
    if is_usable_ident(&candidate, system_name) {
        candidate
    } else {
        format!("Op{}", candidate)
    }
}

fn sanitize_fault_ident(raw: &str, system_name: &str) -> String {
    let candidate = to_pascal_ident(raw);
    if is_usable_ident(&candidate, system_name) && ErrorCategory::from_name(&candidate).fault_name().is_some() {
        candidate
    } else {
        format!("{}Fault", candidate)
    }
}

fn alloc_unique_action_name(base: &str, system_name: &str, used: &mut HashSet<String>) -> String {
    if is_usable_ident(base, system_name) && used.insert(base.to_string()) {
        return base.to_string();
    }
    let mut suffix = 2usize;
    loop {
        let candidate = format!("{}{}", base, suffix);
        if is_usable_ident(&candidate, system_name) && used.insert(candidate.clone()) {
            return candidate;
        }
        suffix += 1;
    }
}

fn derive_op_name(method: &str, path: &str) -> String {
    let mut parts = vec![method.to_string()];
    for seg in path.split('/') {
        let clean = seg.trim_matches(|c| c == '{' || c == '}');
        if !clean.is_empty() {
            parts.push(clean.to_string());
        }
    }
    to_pascal_ident(&parts.join("_"))
}

fn sanitize_param_ident(s: &str, system_name: &str) -> String {
    let mut out = String::new();
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        } else if ch == '-' || ch == '.' {
            if !out.ends_with('_') {
                out.push('_');
            }
        }
    }
    let out = out.trim_matches('_').to_string();
    let candidate = if out.is_empty() || out.chars().next().unwrap().is_ascii_digit() {
        format!("p_{}", out)
    } else {
        out
    };
    if is_usable_ident(&candidate, system_name) {
        candidate
    } else {
        format!("{}_val", candidate)
    }
}

fn alloc_unique_param_name(base: &str, system_name: &str, used: &mut HashSet<String>) -> String {
    if is_usable_ident(base, system_name) && used.insert(base.to_string()) {
        return base.to_string();
    }
    let mut suffix = 2usize;
    loop {
        let candidate = format!("{}_{}", base, suffix);
        if is_usable_ident(&candidate, system_name) && used.insert(candidate.clone()) {
            return candidate;
        }
        suffix += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_generated_bspec(bspec_src: &str) {
        let mut spec = crate::ast::Spec::default();
        crate::parser::parse_into_spec("imported.bspec", bspec_src, &mut spec)
            .unwrap_or_else(|e| panic!("generated bspec failed to parse: {e}\n{bspec_src}"));
        crate::layers::resolve_layers("imported.bspec", &mut spec, None)
            .unwrap_or_else(|e| panic!("generated bspec failed layer resolution: {e:?}\n{bspec_src}"));
        crate::sema::sema_check("imported.bspec", &mut spec)
            .unwrap_or_else(|e| panic!("generated bspec failed sema: {e:?}\n{bspec_src}"));
    }

    #[test]
    fn yaml_anchors_block_scalars_flow_collections_and_3_1_types_work() {
        let yaml_src = r#"
# OpenAPI 3.1 YAML with anchors, block scalars, chained $ref, and type arrays
openapi: 3.1.0
info:
  title: |
    Payments
    Gateway API
  version: '2.1'
components:
  parameters:
    IdemKey: &idem_param
      name: Idempotency-Key
      in: header
      schema: { type: string }
    IgnoreIdemMode:
      name: X-Idempotency-Mode
      in: header
      schema: { type: string }
  schemas:
    AmountAlias:
      $ref: '#/components/schemas/My%20Amount~1v1'
    My Amount/v1:
      type: [integer, 'null']
    ChargeReq:
      type: object
      properties:
        amount:
          $ref: '#/components/schemas/AmountAlias'
        when: { type: integer }
        actor: { type: string }
        user-id: { type: string }
        user_id: { type: integer }
  pathItems:
    ItemById:
      parameters:
        - name: item-id
          in: path
          schema: { type: string }
        - name: limit
          in: query
          schema: { type: string }
      get:
        operationId: getItem
        parameters:
          - name: limit
            in: query
            schema: { type: integer }
        responses:
          200:
            description: >-
              Returns the
              item key
            content:
              application/json:
                schema:
                  type: [string, 'null']
          404:
            description: Missing
      delete:
        responses:
          204:
            description: Deleted
paths:
  /v1/charges:
    post:
      operationId: createCharge
      parameters:
        - *idem_param
        - $ref: '#/components/parameters/IgnoreIdemMode'
      requestBody:
        content:
          application/json:
            schema:
              $ref: '#/components/schemas/ChargeReq'
      responses:
        '201':
          content:
            application/json:
              schema: { type: string }
        '400':
          description: Bad request
        '401':
          description: Unauthorized
        '409':
          description: Duplicate
  /v1/items/{item-id}:
    $ref: '#/components/pathItems/ItemById'
"#;
        let doc = parse_openapi_doc(yaml_src, false).expect("YAML parses");
        let bspec = render_openapi_doc(&doc, "payments.yaml", "Pay").expect("renders bspec");
        check_generated_bspec(&bspec);

        // Header comment stripped multi-line title onto one comment line.
        assert!(bspec.contains("// Service: Payments Gateway API (v2.1)\n"), "{bspec}");
        // Only `Idempotency-Key` matched, not `X-Idempotency-Mode`.
        assert!(bspec.contains("idempotent by(idempotency_key)"), "{bspec}");
        // Keywords & built-ins (`when`, `actor`) sanitized, colliding `user-id` & `user_id` deduplicated!
        assert!(bspec.contains("when_val: int"), "{bspec}");
        assert!(bspec.contains("actor_val: key"), "{bspec}");
        assert!(bspec.contains("user_id: key, user_id_2: int"), "{bspec}");
        // Operation-level `limit: int` overrode path-level `limit: key`, and `{item-id}` became `{item_id}`.
        assert!(bspec.contains("action Pay.GetItem(item_id: key, limit: int) -> key http GET \"/v1/items/{item_id}\""), "{bspec}");
        // `-> key` emitted valid `return item_id`!
        assert!(bspec.contains("return item_id"), "{bspec}");
        // `http DELETE` parses and checks cleanly!
        assert!(bspec.contains("http DELETE \"/v1/items/{item_id}\""), "{bspec}");
    }

    #[test]
    fn cyclic_ref_and_invalid_system_names_are_rejected() {
        let cyclic_json = r##"{
            "openapi": "3.0.0",
            "paths": {
                "/loop": { "$ref": "#/components/pathItems/A" }
            },
            "components": {
                "pathItems": {
                    "A": { "$ref": "#/components/pathItems/B" },
                    "B": { "$ref": "#/components/pathItems/A" }
                }
            }
        }"##;
        let doc = parse_openapi_doc(cyclic_json, true).expect("JSON parses");
        let err = render_openapi_doc(&doc, "cyclic.json", "Pay").unwrap_err();
        assert!(err.contains("cyclic"), "{err}");

        assert!(validate_system_name("Actor").is_err());
        assert!(validate_system_name("layer").is_err());
        assert!(validate_system_name("Pay\nEvil").is_err());
    }

    #[test]
    fn yaml_billion_laughs_alias_bomb_fails_fast_without_oom() {
        let mut bomb = String::from("a0: &a0 [x, x]\n");
        for i in 1..=25 {
            bomb.push_str(&format!(
                "a{i}: &a{i} [*a{}, *a{}]\n",
                i - 1,
                i - 1
            ));
        }
        let started = std::time::Instant::now();
        let err = parse_openapi_doc(&bomb, false).expect_err("alias bomb must fail node budget");
        assert!(started.elapsed() < std::time::Duration::from_secs(1), "took {:?}", started.elapsed());
        assert!(err.contains("node limit"), "{err}");
    }

    #[test]
    fn yaml_anchored_tagged_block_maps_flow_merges_and_map_key_edge_cases() {
        let yaml_src = r#"
openapi: 3.1.0
info:
  &info_anchor title: "Inventory API"
  version: "1.0"
components:
  parameters:
    BaseParam: &base_param
      in: path
      schema: { type: string }
  schemas:
    TaggedObj:
      !!map type: object
      properties:
        count: { type: integer }
paths:
  /items/{id}:
    parameters:
      - &p_inline name: id
        <<: *base_param
    get:
      operationId: getById
      parameters:
        - { <<: *p_inline, description: "merged in flow map" }
      responses:
        "200":
          description: "multi
            line: scalar"
  /items/{item_id}:
    get:
      operationId: getByItemId
      parameters:
        - name: item_id
          in: path
          schema: { type: string }
      responses:
        "200": { description: ok }
    delete:
      operationId: removeByItemId
      parameters:
        - name: item_id
          in: path
          schema: { type: string }
      responses:
        "204": { description: deleted }
"#;
        let doc = parse_openapi_doc(yaml_src, false).expect("YAML parses");
        assert_eq!(
            doc.get("info").and_then(|i| i.get("title")).and_then(|t| t.as_str()),
            Some("Inventory API")
        );
        let bspec = render_openapi_doc(&doc, "items.yaml", "Inv").expect("renders bspec");
        check_generated_bspec(&bspec);
        // Second colliding GET route omitted duplicate `http GET` binding with explanatory note.
        assert!(bspec.contains("http GET \"/items/{id}\""), "{bspec}");
        assert!(bspec.contains("// note: omitted duplicate http GET \"/items/{item_id}\""), "{bspec}");
        assert!(bspec.contains("action Inv.GetByItemId(item_id: key) idempotent timeout 5s {"), "{bspec}");
        // DELETE with path placeholder `{item_id}` and only 204 still emits `on NotFound`!
        let del_section = bspec.split("action Inv.RemoveByItemId").nth(1).unwrap();
        assert!(del_section.contains("on NotFound"), "{del_section}");

        // Invalid `<<` merge key values are rejected in both block and flow mappings.
        for bad_merge in [
            "a:\n  <<: 42\n",
            "a:\n  <<: [123]\n",
            "a: { <<: 'nope', k: 1 }\n",
        ] {
            let err = parse_openapi_doc(bad_merge, false).expect_err("invalid merge value must fail");
            assert!(err.contains("merge key '<<'"), "{bad_merge}: {err}");
        }

        // Multiline quoted scalars and `"http"://foo` without space/EOL in block mode are never mistaken for map keys.
        let multiline_quoted = "msg: \"hello\n  world\": extra\n";
        assert!(parse_openapi_doc(multiline_quoted, false).is_err());
        let no_space_after_quoted_colon = "\"http\"://foo\n";
        assert!(parse_openapi_doc(no_space_after_quoted_colon, false).is_err());

        // Non-ASCII unexpected characters are decoded as full UTF-8 chars in error messages.
        let json_err = yaml::parse_json("é").unwrap_err();
        assert!(json_err.contains("'é'"), "{json_err}");
        let yaml_err = yaml::parse_yaml("a: \"ok\" €\n").unwrap_err();
        assert!(yaml_err.contains("'€'"), "{yaml_err}");
    }

    #[test]
    fn cyclic_and_diamond_combinator_schemas_run_in_linear_time() {
        let mut schemas = String::from(
            r##""Loop": { "oneOf": [{ "$ref": "#/components/schemas/Loop" }] },
               "LeafInt": { "allOf": [{ "type": "integer" }] }"##,
        );
        for d in (0..30).rev() {
            let next = if d == 29 {
                "#/components/schemas/LeafInt".to_string()
            } else {
                format!("#/components/schemas/D{}", d + 1)
            };
            schemas.push_str(&format!(
                r##", "D{d}": {{ "oneOf": [{{ "$ref": "{next}" }}, {{ "$ref": "{next}" }}] }}"##
            ));
        }
        let json = format!(
            r##"{{
                "openapi": "3.1.0",
                "paths": {{
                    "/check": {{
                        "post": {{
                            "operationId": "runCheck",
                            "requestBody": {{
                                "content": {{
                                    "application/json": {{
                                        "schema": {{
                                            "type": "object",
                                            "properties": {{
                                                "self_loop": {{ "$ref": "#/components/schemas/Loop" }},
                                                "diamond": {{ "$ref": "#/components/schemas/D0" }}
                                            }}
                                        }}
                                    }}
                                }}
                            }},
                            "responses": {{ "200": {{ "description": "ok" }} }}
                        }}
                    }}
                }},
                "components": {{ "schemas": {{ {schemas} }} }}
            }}"##
        );
        let started = std::time::Instant::now();
        let doc = parse_openapi_doc(&json, true).expect("JSON parses");
        let bspec = render_openapi_doc(&doc, "comb.json", "Comb").expect("renders bspec");
        assert!(started.elapsed() < std::time::Duration::from_secs(1), "took {:?}", started.elapsed());
        check_generated_bspec(&bspec);
        assert!(bspec.contains("self_loop: key, diamond: int"), "{bspec}");
    }
}
