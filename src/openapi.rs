use std::collections::HashSet;
use std::fs;
use std::path::Path;

use serde_json::Value;

/// Imports an OpenAPI 3.0 / 3.1 document (JSON or YAML) into a complete,
/// self-contained `.bspec` file with `system <Name>` and `action <Name>.<Op>(...) http <METHOD> "<path>"`.
pub fn import_openapi_to_bspec(spec_path: &Path, system_name: &str) -> Result<String, String> {
    let raw = fs::read_to_string(spec_path)
        .map_err(|e| format!("failed to read '{}': {}", spec_path.display(), e))?;

    let doc: Value = if raw.trim_start().starts_with('{') {
        serde_json::from_str(&raw)
            .map_err(|e| format!("failed to parse OpenAPI JSON '{}': {}", spec_path.display(), e))?
    } else {
        serde_yaml::from_str(&raw)
            .map_err(|e| format!("failed to parse OpenAPI YAML '{}': {}", spec_path.display(), e))?
    };

    let paths = doc
        .get("paths")
        .and_then(|v| v.as_object())
        .ok_or_else(|| "OpenAPI document is missing top-level 'paths' object".to_string())?;

    let mut out = String::new();
    out.push_str(&format!(
        "// Imported from OpenAPI spec '{}' by bspec-rs\n",
        spec_path.display()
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
        out.push_str(&format!("// Service: {} (v{})\n", title, ver));
    }
    out.push_str(&format!("\nsystem {}\n\n", system_name));

    let http_methods = ["get", "post", "put", "patch", "delete"];
    let mut used_action_names: HashSet<String> = HashSet::new();

    for (path_str, path_item) in paths {
        let Some(path_obj) = path_item.as_object() else {
            continue;
        };
        let shared_params = path_obj
            .get("parameters")
            .and_then(|v| v.as_array())
            .cloned()
            .unwrap_or_default();

        for method in http_methods {
            let Some(op) = path_obj.get(method).and_then(|v| v.as_object()) else {
                continue;
            };
            let op_name_raw = op
                .get("operationId")
                .and_then(|v| v.as_str())
                .map(|s| to_pascal_ident(s))
                .unwrap_or_else(|| derive_op_name(method, path_str));

            let mut op_name = op_name_raw.clone();
            let mut suffix = 2usize;
            while !used_action_names.insert(op_name.clone()) {
                op_name = format!("{}{}", op_name_raw, suffix);
                suffix += 1;
            }

            // Collect parameters from path/query/header + JSON requestBody properties
            let mut params: Vec<(String, String)> = Vec::new();
            let mut seen_params: HashSet<String> = HashSet::new();
            let mut has_idem_header: Option<String> = None;

            let mut all_params = shared_params.clone();
            if let Some(op_params) = op.get("parameters").and_then(|v| v.as_array()) {
                all_params.extend(op_params.iter().cloned());
            }
            for p in &all_params {
                let p_resolved = resolve_ref(&doc, p);
                if let Some(pname_raw) = p_resolved.get("name").and_then(|v| v.as_str()) {
                    let pname = sanitize_ident(pname_raw);
                    let in_loc = p_resolved.get("in").and_then(|v| v.as_str()).unwrap_or("");
                    if in_loc == "header"
                        && pname_raw.to_ascii_lowercase().contains("idempotency")
                    {
                        has_idem_header = Some(pname.clone());
                    }
                    let bty = p_resolved
                        .get("schema")
                        .map(|s| map_openapi_type(&doc, s))
                        .unwrap_or_else(|| "key".to_string());
                    if seen_params.insert(pname.clone()) {
                        params.push((pname, bty));
                    }
                }
            }

            if let Some(req_body) = op.get("requestBody") {
                let rb = resolve_ref(&doc, req_body);
                if let Some(schema) = rb
                    .get("content")
                    .and_then(|c| c.get("application/json"))
                    .and_then(|ct| ct.get("schema"))
                {
                    let s = resolve_ref(&doc, schema);
                    if let Some(props) = s.get("properties").and_then(|p| p.as_object()) {
                        for (prop_name, prop_schema) in props {
                            let pname = sanitize_ident(prop_name);
                            let bty = map_openapi_type(&doc, prop_schema);
                            if seen_params.insert(pname.clone()) {
                                params.push((pname, bty));
                            }
                        }
                    }
                }
            }

            // Determine return type from 200 / 201 response schema (primitive scalar if present)
            let mut ret_type: Option<String> = None;
            let mut has_401 = false;
            let mut has_404 = false;
            let mut has_409 = false;
            let mut faults: Vec<String> = Vec::new();

            if let Some(responses) = op.get("responses").and_then(|r| r.as_object()) {
                for (code, resp_val) in responses {
                    let resp = resolve_ref(&doc, resp_val);
                    match code.as_str() {
                        "200" | "201" => {
                            if ret_type.is_none() {
                                if let Some(schema) = resp
                                    .get("content")
                                    .and_then(|c| c.get("application/json"))
                                    .and_then(|ct| ct.get("schema"))
                                {
                                    let s = resolve_ref(&doc, schema);
                                    if let Some(t) = s.get("type").and_then(|v| v.as_str()) {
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
                            let fname = format!("{}Rejected", op_name);
                            if !faults.contains(&fname) {
                                faults.push(fname);
                            }
                        }
                        _ => {}
                    }
                }
            }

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

            out.push_str(&format!(
                "action {}.{}({}){} http {} \"{}\"{} timeout 5s{} {{\n",
                system_name,
                op_name,
                param_list.join(", "),
                ret_clause,
                method.to_ascii_uppercase(),
                path_str,
                idem_clause,
                faults_clause
            ));
            if has_401 {
                out.push_str("    on Unauthorized\n");
            }
            if has_404 {
                out.push_str("    on NotFound\n");
            }
            if has_409 {
                out.push_str("    on DuplicateRequest\n");
            }
            for f in &faults {
                out.push_str(&format!("    on {}\n", f));
            }
            out.push_str("    on ResourceUnavailable\n");
            out.push_str("    on Timeout\n");
            if let Some(ref rt) = ret_type {
                let def_val = match rt.as_str() {
                    "int" => "0",
                    "bool" => "true",
                    _ => "0",
                };
                if rt == "int" || rt == "bool" {
                    out.push_str(&format!("    on Ok {{\n        return {}\n    }}\n", def_val));
                } else {
                    out.push_str("    on Ok\n");
                }
            } else {
                out.push_str("    on Ok\n");
            }
            out.push_str("}\n\n");
        }
    }

    Ok(out)
}

fn resolve_ref<'a>(doc: &'a Value, val: &'a Value) -> &'a Value {
    if let Some(r) = val.get("$ref").and_then(|v| v.as_str()) {
        if let Some(ptr) = r.strip_prefix('#') {
            if let Some(target) = doc.pointer(ptr) {
                return target;
            }
        }
    }
    val
}

fn map_openapi_type(doc: &Value, schema: &Value) -> String {
    let s = resolve_ref(doc, schema);
    match s.get("type").and_then(|v| v.as_str()) {
        Some("integer") | Some("number") => "int".to_string(),
        Some("boolean") => "bool".to_string(),
        _ => "key".to_string(),
    }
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

fn sanitize_ident(s: &str) -> String {
    let mut out = String::new();
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        } else if ch == '-' {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().unwrap().is_ascii_digit() {
        format!("p_{}", out)
    } else {
        match out.as_str() {
            "action" | "resource" | "event" | "rule" | "system" | "group" | "relation"
            | "permission" | "state" | "int" | "bool" | "key" | "actor" | "on" | "tx"
            | "if" | "else" | "return" | "call" | "try" | "let" | "query" | "create"
            | "upsert" | "delete" | "spawn" | "assume" | "http" => format!("{}_val", out),
            _ => out,
        }
    }
}
