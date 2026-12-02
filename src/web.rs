use std::collections::HashMap;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::time::Instant;

use crate::ast::Spec;
use crate::db::{BindVal, Db};
use crate::layers;
use crate::optimize;
use crate::parser;
use crate::sema;
use crate::verify::{self, json_escape_str, VerifyFinding, VerifyOptions};

const UI_HTML: &str = include_str!("ui.html");

pub fn run_server(db_path: &str, port: u16) -> Result<(), String> {
    let db = Db::open(db_path)?;
    db.seed_if_empty()?;

    let addr = format!("127.0.0.1:{}", port);
    let listener = TcpListener::bind(&addr).map_err(|e| format!("bind {} failed: {}", addr, e))?;
    println!("bspec web UI running at http://{} (db: {})", addr, db_path);

    for stream in listener.incoming() {
        match stream {
            Ok(mut s) => {
                if let Err(e) = handle_client(&mut s, &db) {
                    eprintln!("http error: {}", e);
                }
            }
            Err(e) => eprintln!("accept error: {}", e),
        }
    }
    Ok(())
}

fn handle_client(stream: &mut TcpStream, db: &Db) -> Result<(), String> {
    let mut buf = Vec::new();
    let mut tmp = [0u8; 4096];
    let mut header_end = None;
    let mut content_len = 0usize;

    loop {
        let n = stream.read(&mut tmp).map_err(|e| e.to_string())?;
        if n == 0 {
            break;
        }
        buf.extend_from_slice(&tmp[..n]);
        if header_end.is_none() {
            if let Some(pos) = find_subslice(&buf, b"\r\n\r\n") {
                header_end = Some(pos + 4);
                let hdr_str = String::from_utf8_lossy(&buf[..pos]);
                for line in hdr_str.lines() {
                    if let Some(v) = line.strip_prefix("Content-Length:").or_else(|| line.strip_prefix("content-length:")) {
                        content_len = v.trim().parse().unwrap_or(0);
                    }
                }
            }
        }
        if let Some(he) = header_end {
            if buf.len() >= he + content_len {
                break;
            }
        }
        if buf.len() > 2 * 1024 * 1024 {
            return Err("request too large".to_string());
        }
    }

    let Some(he) = header_end else {
        return Ok(());
    };
    let hdr_str = String::from_utf8_lossy(&buf[..he - 4]);
    let first_line = hdr_str.lines().next().unwrap_or("");
    let mut parts = first_line.split_whitespace();
    let method = parts.next().unwrap_or("GET");
    let full_path = parts.next().unwrap_or("/");
    let (path, _query) = full_path.split_once('?').unwrap_or((full_path, ""));
    let body = String::from_utf8_lossy(&buf[he..(he + content_len).min(buf.len())]).into_owned();

    let (status, content_type, resp_body) = match route(method, path, &body, db) {
        Ok(r) => r,
        Err(msg) => (
            "400 Bad Request",
            "application/json",
            format!("{{\"error\":{}}}", json_escape_str(&msg)),
        ),
    };

    let resp = format!(
        "HTTP/1.1 {}\r\nContent-Type: {}; charset=utf-8\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
        status,
        content_type,
        resp_body.len(),
        resp_body
    );
    stream.write_all(resp.as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

fn find_subslice(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

fn route(method: &str, path: &str, body: &str, db: &Db) -> Result<(&'static str, &'static str, String), String> {
    if method == "GET" && (path == "/" || path == "/index.html") {
        return Ok(("200 OK", "text/html", UI_HTML.to_string()));
    }
    if method == "GET" && path == "/api/state" {
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }
    if method == "POST" && path == "/api/reset" {
        db.reset_to_banking_example()?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }
    if method == "POST" && path == "/api/optimize" {
        let all_src = db.render_all_bspec()?;
        let mut spec = Spec::default();
        parser::parse_into_spec("db.bspec", &all_src, &mut spec)?;
        let changes = optimize::optimize_spec(&mut spec);
        if !changes.is_empty() {
            db.replace_from_spec(&spec)?;
        }
        let state_json = build_state_json(db)?;
        // Inject `opt_changes` array into the response JSON
        let mut ch_json = String::from(",\"opt_changes\":[");
        for (i, c) in changes.iter().enumerate() {
            if i > 0 { ch_json.push(','); }
            ch_json.push_str(&format!(
                "{{\"pass\":{},\"target\":{},\"description\":{}}}",
                json_escape_str(&c.pass),
                json_escape_str(&c.target),
                json_escape_str(&c.description)
            ));
        }
        ch_json.push(']');
        let merged = format!("{}{}}}", &state_json[..state_json.len() - 1], ch_json);
        return Ok(("200 OK", "application/json", merged));
    }
    if method == "POST" && path == "/api/import" {
        let bspec_src = if body.trim_start().starts_with('{') {
            let obj = parse_json_object(body)?;
            req_str(&obj, "bspec")?
        } else {
            body.to_string()
        };
        let mut spec = Spec::default();
        parser::parse_into_spec("import.bspec", &bspec_src, &mut spec)?;
        db.replace_from_spec(&spec)?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }

    // ---- Layers ----
    if method == "POST" && path == "/api/layers" {
        let obj = parse_json_object(body)?;
        let name = req_str(&obj, "name")?;
        let parent = opt_str(&obj, "parent_name").filter(|s| !s.is_empty());
        let subsystem = opt_str(&obj, "subsystem").unwrap_or_else(|| "Payments".to_string());
        let max_ord = db.query("SELECT COALESCE(MAX(sort_order), -1) FROM layers", &[], |r| r.int(0))?[0];
        db.execute(
            "INSERT INTO layers (name, parent_name, subsystem, sort_order) VALUES (?, ?, ?, ?)",
            &[
                BindVal::Text(&name),
                BindVal::OptText(parent.as_deref()),
                BindVal::Text(&subsystem),
                BindVal::Int(max_ord + 1),
            ],
        )?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }

    // ---- Rules ----
    if method == "POST" && path == "/api/rules" {
        let obj = parse_json_object(body)?;
        let layer_id = req_i64(&obj, "layer_id")?;
        let name = req_str(&obj, "name")?;
        let rule_body = req_str(&obj, "body")?;
        db.execute(
            "INSERT INTO rules (layer_id, name, body) VALUES (?, ?, ?)",
            &[BindVal::Int(layer_id), BindVal::Text(&name), BindVal::Text(&rule_body)],
        )?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }
    if let Some(id_s) = path.strip_prefix("/api/rules/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid rule id")?;
        if method == "PUT" {
            let obj = parse_json_object(body)?;
            let name = req_str(&obj, "name")?;
            let rule_body = req_str(&obj, "body")?;
            db.execute(
                "UPDATE rules SET name = ?, body = ? WHERE id = ?",
                &[BindVal::Text(&name), BindVal::Text(&rule_body), BindVal::Int(id)],
            )?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
        if method == "DELETE" {
            db.execute("DELETE FROM rules WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
    }

    // ---- Resource States & Fields ----
    if method == "POST" && path == "/api/resource_states" {
        let obj = parse_json_object(body)?;
        let res_id = req_i64(&obj, "resource_id")?;
        let name = req_str(&obj, "name")?;
        let mapped_to = opt_str(&obj, "mapped_to").unwrap_or_default();
        db.execute(
            "INSERT INTO resource_states (resource_id, name, mapped_to) VALUES (?, ?, ?)",
            &[BindVal::Int(res_id), BindVal::Text(&name), BindVal::Text(&mapped_to)],
        )?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }
    if let Some(id_s) = path.strip_prefix("/api/resource_states/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid state id")?;
        if method == "PUT" {
            let obj = parse_json_object(body)?;
            let name = req_str(&obj, "name")?;
            let mapped_to = opt_str(&obj, "mapped_to").unwrap_or_default();
            db.execute(
                "UPDATE resource_states SET name = ?, mapped_to = ? WHERE id = ?",
                &[BindVal::Text(&name), BindVal::Text(&mapped_to), BindVal::Int(id)],
            )?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
        if method == "DELETE" {
            db.execute("DELETE FROM resource_states WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
    }

    if method == "POST" && path == "/api/resource_fields" {
        let obj = parse_json_object(body)?;
        let res_id = req_i64(&obj, "resource_id")?;
        let name = req_str(&obj, "name")?;
        let field_type = req_str(&obj, "field_type")?;
        db.execute(
            "INSERT INTO resource_fields (resource_id, name, field_type) VALUES (?, ?, ?)",
            &[BindVal::Int(res_id), BindVal::Text(&name), BindVal::Text(&field_type)],
        )?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }
    if let Some(id_s) = path.strip_prefix("/api/resource_fields/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid field id")?;
        if method == "DELETE" {
            db.execute("DELETE FROM resource_fields WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
    }

    if method == "POST" && path == "/api/resource_indexes" {
        let obj = parse_json_object(body)?;
        let res_id = req_i64(&obj, "resource_id")?;
        let columns_csv = req_str(&obj, "columns_csv")?;
        let is_unique = match obj.get("is_unique") {
            Some(JsonVal::Bool(b)) => if *b { 1 } else { 0 },
            Some(JsonVal::Num(n)) => if *n != 0 { 1 } else { 0 },
            _ => 0,
        };
        db.execute(
            "INSERT INTO resource_indexes (resource_id, is_unique, columns_csv) VALUES (?, ?, ?)",
            &[BindVal::Int(res_id), BindVal::Int(is_unique), BindVal::Text(&columns_csv)],
        )?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }
    if let Some(id_s) = path.strip_prefix("/api/resource_indexes/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid index id")?;
        if method == "DELETE" {
            db.execute("DELETE FROM resource_indexes WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
    }

    // ---- Systems ----
    if method == "POST" && path == "/api/systems" {
        let obj = parse_json_object(body)?;
        let layer_id = req_i64(&obj, "layer_id")?;
        let name = req_str(&obj, "name")?;
        let groups_csv = opt_str(&obj, "groups_csv").unwrap_or_default();
        db.execute(
            "INSERT INTO systems (layer_id, name, groups_csv) VALUES (?, ?, ?)",
            &[BindVal::Int(layer_id), BindVal::Text(&name), BindVal::Text(&groups_csv)],
        )?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }
    if let Some(id_s) = path.strip_prefix("/api/systems/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid system id")?;
        if method == "DELETE" {
            db.execute("DELETE FROM systems WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
    }

    // ---- Action Faults, Calls & Branches ----
    if let Some(rest) = path.strip_prefix("/api/actions/") {
        if let Some(id_s) = rest.strip_suffix("/faults") {
            if method == "PUT" {
                let id: i64 = id_s.parse().map_err(|_| "invalid action id")?;
                let obj = parse_json_object(body)?;
                let faults_csv = opt_str(&obj, "faults_csv").unwrap_or_default();
                db.execute(
                    "UPDATE actions SET faults_csv = ? WHERE id = ?",
                    &[BindVal::Text(&faults_csv), BindVal::Int(id)],
                )?;
                return Ok(("200 OK", "application/json", build_state_json(db)?));
            }
        }
        if let Some(id_s) = rest.strip_suffix("/calls") {
            if method == "PUT" {
                let id: i64 = id_s.parse().map_err(|_| "invalid action id")?;
                let obj = parse_json_object(body)?;
                let calls_csv = opt_str(&obj, "calls_csv").unwrap_or_default();
                db.execute(
                    "UPDATE actions SET calls_csv = ? WHERE id = ?",
                    &[BindVal::Text(&calls_csv), BindVal::Int(id)],
                )?;
                return Ok(("200 OK", "application/json", build_state_json(db)?));
            }
        }
        if let Some(id_s) = rest.strip_suffix("/return_type") {
            if method == "PUT" {
                let id: i64 = id_s.parse().map_err(|_| "invalid action id")?;
                let obj = parse_json_object(body)?;
                let return_type = opt_str(&obj, "return_type").unwrap_or_default();
                db.execute(
                    "UPDATE actions SET return_type = ? WHERE id = ?",
                    &[BindVal::Text(&return_type), BindVal::Int(id)],
                )?;
                return Ok(("200 OK", "application/json", build_state_json(db)?));
            }
        }
        if let Some(id_s) = rest.strip_suffix("/idempotent") {
            if method == "PUT" {
                let id: i64 = id_s.parse().map_err(|_| "invalid action id")?;
                let obj = parse_json_object(body)?;
                let val = match obj.get("idempotent") {
                    Some(JsonVal::Bool(b)) => if *b { 1 } else { 0 },
                    Some(JsonVal::Num(n)) => if *n != 0 { 1 } else { 0 },
                    _ => 0,
                };
                let ikey = opt_str(&obj, "idempotency_key").unwrap_or_default();
                db.execute(
                    "UPDATE actions SET idempotent = ?, idempotency_key = ? WHERE id = ?",
                    &[BindVal::Int(val), BindVal::Text(&ikey), BindVal::Int(id)],
                )?;
                return Ok(("200 OK", "application/json", build_state_json(db)?));
            }
        }
    }
    if method == "POST" && path == "/api/action_branches" {
        let obj = parse_json_object(body)?;
        let action_id = req_i64(&obj, "action_id")?;
        let category = req_str(&obj, "category")?;
        let subcode = opt_str(&obj, "subcode").unwrap_or_default();
        let spawns_csv = opt_str(&obj, "spawns_csv").unwrap_or_default();
        let body_txt = opt_str(&obj, "body_txt").unwrap_or_default();
        let max_ord = db.query(
            "SELECT COALESCE(MAX(sort_order), -1) FROM action_branches WHERE action_id = ?",
            &[BindVal::Int(action_id)],
            |r| r.int(0),
        )?[0];
        db.execute(
            "INSERT INTO action_branches (action_id, sort_order, category, subcode, spawns_csv, body_txt) VALUES (?, ?, ?, ?, ?, ?)",
            &[
                BindVal::Int(action_id),
                BindVal::Int(max_ord + 1),
                BindVal::Text(&category),
                BindVal::Text(&subcode),
                BindVal::Text(&spawns_csv),
                BindVal::Text(&body_txt),
            ],
        )?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }
    if let Some(id_s) = path.strip_prefix("/api/action_branches/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid branch id")?;
        if method == "PUT" {
            let obj = parse_json_object(body)?;
            let body_txt = opt_str(&obj, "body_txt").unwrap_or_default();
            db.execute(
                "UPDATE action_branches SET body_txt = ? WHERE id = ?",
                &[BindVal::Text(&body_txt), BindVal::Int(id)],
            )?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
        if method == "DELETE" {
            db.execute("DELETE FROM action_branches WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
    }

    // ---- Events ----
    if let Some(rest) = path.strip_prefix("/api/events/") {
        if let Some(id_s) = rest.strip_suffix("/idempotent") {
            if method == "PUT" {
                let id: i64 = id_s.parse().map_err(|_| "invalid event id")?;
                let obj = parse_json_object(body)?;
                let val = match obj.get("idempotent") {
                    Some(JsonVal::Bool(b)) => if *b { 1 } else { 0 },
                    Some(JsonVal::Num(n)) => if *n != 0 { 1 } else { 0 },
                    _ => 0,
                };
                let ikey = opt_str(&obj, "idempotency_key").unwrap_or_default();
                db.execute(
                    "UPDATE events SET idempotent = ?, idempotency_key = ? WHERE id = ?",
                    &[BindVal::Int(val), BindVal::Text(&ikey), BindVal::Int(id)],
                )?;
                return Ok(("200 OK", "application/json", build_state_json(db)?));
            }
        }
    }

    // ---- Event State Handlers ----
    if method == "POST" && path == "/api/event_handlers" {
        let obj = parse_json_object(body)?;
        let event_id = req_i64(&obj, "event_id")?;
        let state_name = req_str(&obj, "state_name")?;
        let calls_csv = opt_str(&obj, "calls_csv").unwrap_or_default();
        let spawns_csv = opt_str(&obj, "spawns_csv").unwrap_or_default();
        let body_txt = opt_str(&obj, "body_txt").unwrap_or_default();
        let max_ord = db.query(
            "SELECT COALESCE(MAX(sort_order), -1) FROM event_handlers WHERE event_id = ?",
            &[BindVal::Int(event_id)],
            |r| r.int(0),
        )?[0];
        db.execute(
            "INSERT INTO event_handlers (event_id, sort_order, state_name, calls_csv, spawns_csv, body_txt) VALUES (?, ?, ?, ?, ?, ?)",
            &[
                BindVal::Int(event_id),
                BindVal::Int(max_ord + 1),
                BindVal::Text(&state_name),
                BindVal::Text(&calls_csv),
                BindVal::Text(&spawns_csv),
                BindVal::Text(&body_txt),
            ],
        )?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }
    if let Some(id_s) = path.strip_prefix("/api/event_handlers/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid event handler id")?;
        if method == "PUT" {
            let obj = parse_json_object(body)?;
            let body_txt = opt_str(&obj, "body_txt").unwrap_or_default();
            db.execute(
                "UPDATE event_handlers SET body_txt = ? WHERE id = ?",
                &[BindVal::Text(&body_txt), BindVal::Int(id)],
            )?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
        if method == "DELETE" {
            db.execute("DELETE FROM event_handlers WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
    }

    // ---- Delegations ----
    if method == "POST" && path == "/api/delegations" {
        let obj = parse_json_object(body)?;
        let from_layer_id = req_i64(&obj, "from_layer_id")?;
        let target_layer = req_str(&obj, "target_layer")?;
        let item_kind = req_str(&obj, "item_kind")?;
        let item_name = req_str(&obj, "item_name")?;
        let categories = opt_str(&obj, "categories").unwrap_or_default();
        db.execute(
            "INSERT INTO delegations (from_layer_id, target_layer, item_kind, item_name, categories) VALUES (?, ?, ?, ?, ?)",
            &[
                BindVal::Int(from_layer_id),
                BindVal::Text(&target_layer),
                BindVal::Text(&item_kind),
                BindVal::Text(&item_name),
                BindVal::Text(&categories),
            ],
        )?;
        return Ok(("200 OK", "application/json", build_state_json(db)?));
    }
    if let Some(id_s) = path.strip_prefix("/api/delegations/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid delegation id")?;
        if method == "DELETE" {
            db.execute("DELETE FROM delegations WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(("200 OK", "application/json", build_state_json(db)?));
        }
    }

    Ok((
        "404 Not Found",
        "application/json",
        "{\"error\":\"not found\"}".to_string(),
    ))
}

/* ---- Live Verification + Full State Serialization ---- */

struct LayerVerifyReport {
    ok: bool,
    elapsed_ms: f64,
    errors: Vec<String>,
    findings: Vec<VerifyFinding>,
}

fn verify_layer_from_source(all_src: &str, layer_name: &str) -> LayerVerifyReport {
    let start = Instant::now();
    let mut spec = Spec::default();
    if let Err(e) = parser::parse_into_spec(layer_name, all_src, &mut spec) {
        return LayerVerifyReport {
            ok: false,
            elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
            errors: vec![e],
            findings: Vec::new(),
        };
    }
    if let Err(errs) = layers::resolve_layers(layer_name, &mut spec, Some(layer_name)) {
        return LayerVerifyReport {
            ok: false,
            elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
            errors: errs,
            findings: Vec::new(),
        };
    }
    if let Err(errs) = sema::sema_check(layer_name, &mut spec) {
        return LayerVerifyReport {
            ok: false,
            elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
            errors: errs,
            findings: Vec::new(),
        };
    }
    let findings = verify::verify_spec_collect(
        layer_name,
        &spec,
        VerifyOptions {
            scope: 3,
            json_mode: false,
        },
    );
    LayerVerifyReport {
        ok: findings.is_empty(),
        elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
        errors: Vec::new(),
        findings,
    }
}

fn build_state_json(db: &Db) -> Result<String, String> {
    let layers = db.load_layers()?;
    let all_bspec = db.render_all_bspec()?;

    let mut out = String::from("{\"layers\":[");
    for (i, l) in layers.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let layer_src = db.render_layer_bspec(l)?;
        let report = verify_layer_from_source(&all_bspec, &l.name);

        out.push_str(&format!(
            "{{\"id\":{},\"name\":{},\"parent_name\":{},\"subsystem\":{},\"bspec\":{},\"verify\":{{",
            l.id,
            json_escape_str(&l.name),
            match &l.parent_name {
                Some(p) => json_escape_str(p),
                None => "null".to_string(),
            },
            json_escape_str(&l.subsystem),
            json_escape_str(&layer_src)
        ));
        out.push_str(&format!(
            "\"ok\":{},\"elapsed_ms\":{:.2},\"errors\":[",
            report.ok, report.elapsed_ms
        ));
        for (ei, err) in report.errors.iter().enumerate() {
            if ei > 0 {
                out.push(',');
            }
            out.push_str(&json_escape_str(err));
        }
        out.push_str("],\"findings\":[");
        for (fi, f) in report.findings.iter().enumerate() {
            if fi > 0 {
                out.push(',');
            }
            out.push_str(&format!(
                "{{\"kind\":{},\"subject\":{},\"branch\":{},\"rule\":{},\"message\":{},\"counterexample\":{}}}",
                json_escape_str(&f.kind),
                json_escape_str(&f.subject),
                f.branch.as_deref().map(json_escape_str).unwrap_or_else(|| "null".to_string()),
                f.rule.as_deref().map(json_escape_str).unwrap_or_else(|| "null".to_string()),
                json_escape_str(&f.message),
                f.counterexample_json.as_deref().unwrap_or("null"),
            ));
        }
        out.push_str("]}}");
    }

    // Systems
    out.push_str("],\"systems\":[");
    let systems = db.query("SELECT id, layer_id, name, groups_csv FROM systems ORDER BY id", &[], |r| {
        (r.int(0), r.int(1), r.text(2), r.text(3))
    })?;
    for (i, (id, lid, name, grps)) in systems.iter().enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"name\":{},\"groups_csv\":{}}}",
            id, lid, json_escape_str(name), json_escape_str(grps)
        ));
    }

    // Groups
    out.push_str("],\"groups\":[");
    let groups = db.query("SELECT id, layer_id, name, parents_csv FROM groups ORDER BY id", &[], |r| {
        (r.int(0), r.int(1), r.text(2), r.text(3))
    })?;
    for (i, (id, lid, name, parents)) in groups.iter().enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"name\":{},\"parents_csv\":{}}}",
            id, lid, json_escape_str(name), json_escape_str(parents)
        ));
    }

    // Resources (with states & fields nested)
    out.push_str("],\"resources\":[");
    let resources = db.query(
        "SELECT id, layer_id, name, is_refinement, initial_state FROM resources ORDER BY id",
        &[],
        |r| (r.int(0), r.int(1), r.text(2), r.int(3) != 0, r.text(4)),
    )?;
    for (i, (id, lid, name, is_ref, init_st)) in resources.iter().enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"name\":{},\"is_refinement\":{},\"initial_state\":{},\"states\":[",
            id, lid, json_escape_str(name), is_ref, json_escape_str(init_st)
        ));
        let states = db.query(
            "SELECT id, name, mapped_to FROM resource_states WHERE resource_id = ? ORDER BY id",
            &[BindVal::Int(*id)],
            |r| (r.int(0), r.text(1), r.text(2)),
        )?;
        for (si, (sid, sn, sm)) in states.iter().enumerate() {
            if si > 0 { out.push(','); }
            out.push_str(&format!(
                "{{\"id\":{},\"name\":{},\"mapped_to\":{}}}",
                sid, json_escape_str(sn), json_escape_str(sm)
            ));
        }
        out.push_str("],\"fields\":[");
        let fields = db.query(
            "SELECT id, name, field_type FROM resource_fields WHERE resource_id = ? ORDER BY id",
            &[BindVal::Int(*id)],
            |r| (r.int(0), r.text(1), r.text(2)),
        )?;
        for (fi, (fid, fnm, fty)) in fields.iter().enumerate() {
            if fi > 0 { out.push(','); }
            out.push_str(&format!(
                "{{\"id\":{},\"name\":{},\"field_type\":{}}}",
                fid, json_escape_str(fnm), json_escape_str(fty)
            ));
        }
        out.push_str("],\"indexes\":[");
        let indexes = db.query(
            "SELECT id, is_unique, columns_csv FROM resource_indexes WHERE resource_id = ? ORDER BY id",
            &[BindVal::Int(*id)],
            |r| (r.int(0), r.int(1) != 0, r.text(2)),
        )?;
        for (ii, (iid, isu, cols)) in indexes.iter().enumerate() {
            if ii > 0 { out.push(','); }
            out.push_str(&format!(
                "{{\"id\":{},\"is_unique\":{},\"columns_csv\":{}}}",
                iid, isu, json_escape_str(cols)
            ));
        }
        out.push_str("]}");
    }

    // Relations
    out.push_str("],\"relations\":[");
    let rels = db.query(
        "SELECT id, layer_id, name, left_type, right_type FROM relations ORDER BY id",
        &[],
        |r| (r.int(0), r.int(1), r.text(2), r.text(3), r.text(4)),
    )?;
    for (i, (id, lid, name, lt, rt)) in rels.iter().enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"name\":{},\"left_type\":{},\"right_type\":{}}}",
            id, lid, json_escape_str(name), json_escape_str(lt), json_escape_str(rt)
        ));
    }

    // Rules
    out.push_str("],\"rules\":[");
    let rules = db.query("SELECT id, layer_id, name, body FROM rules ORDER BY id", &[], |r| {
        (r.int(0), r.int(1), r.text(2), r.text(3))
    })?;
    for (i, (id, lid, name, body)) in rules.iter().enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"name\":{},\"body\":{}}}",
            id, lid, json_escape_str(name), json_escape_str(body)
        ));
    }

    // Liveness rules
    out.push_str("],\"liveness\":[");
    let lvs = db.query(
        "SELECT id, layer_id, name, res_name, from_state, targets_pipe FROM liveness_rules ORDER BY id",
        &[],
        |r| (r.int(0), r.int(1), r.text(2), r.text(3), r.text(4), r.text(5)),
    )?;
    for (i, (id, lid, name, rname, fst, tp)) in lvs.iter().enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"name\":{},\"res_name\":{},\"from_state\":{},\"targets_pipe\":{}}}",
            id, lid, json_escape_str(name), json_escape_str(rname), json_escape_str(fst), json_escape_str(tp)
        ));
    }

    // Permissions
    out.push_str("],\"permissions\":[");
    let perms = db.query(
        "SELECT id, layer_id, name, action_name, params_csv, body FROM permissions ORDER BY id",
        &[],
        |r| (r.int(0), r.int(1), r.text(2), r.text(3), r.text(4), r.text(5)),
    )?;
    for (i, (id, lid, name, act, params, body)) in perms.iter().enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"name\":{},\"action_name\":{},\"params_csv\":{},\"body\":{}}}",
            id, lid, json_escape_str(name), json_escape_str(act), json_escape_str(params), json_escape_str(body)
        ));
    }

    // Actions (with branches nested)
    out.push_str("],\"actions\":[");
    let actions = db.query(
        "SELECT id, layer_id, system_name, name, is_refinement, idempotent, idempotency_key, params_decl, return_type, faults_csv, calls_csv FROM actions ORDER BY id",
        &[],
        |r| (r.int(0), r.int(1), r.text(2), r.text(3), r.int(4) != 0, r.int(5) != 0, r.text(6), r.text(7), r.text(8), r.text(9), r.text(10)),
    )?;
    for (i, (id, lid, sys_name, name, is_ref, is_idem, idem_key, params, ret_ty, faults_csv, calls_csv)) in actions.iter().enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"system_name\":{},\"name\":{},\"is_refinement\":{},\"idempotent\":{},\"idempotency_key\":{},\"params_decl\":{},\"return_type\":{},\"faults_csv\":{},\"calls_csv\":{},\"branches\":[",
            id, lid, json_escape_str(sys_name), json_escape_str(name), is_ref, is_idem, json_escape_str(idem_key), json_escape_str(params), json_escape_str(ret_ty), json_escape_str(faults_csv), json_escape_str(calls_csv)
        ));
        let branches = db.query(
            "SELECT id, category, subcode, spawns_csv, body_txt FROM action_branches WHERE action_id = ? ORDER BY sort_order, id",
            &[BindVal::Int(*id)],
            |r| (r.int(0), r.text(1), r.text(2), r.text(3), r.text(4)),
        )?;
        for (bi, (bid, cat, sub, sp, body_txt)) in branches.iter().enumerate() {
            if bi > 0 { out.push(','); }
            out.push_str(&format!(
                "{{\"id\":{},\"category\":{},\"subcode\":{},\"spawns_csv\":{},\"body_txt\":{}}}",
                bid, json_escape_str(cat), json_escape_str(sub), json_escape_str(sp), json_escape_str(body_txt)
            ));
        }
        out.push_str("]}");
    }

    // Events (with state handlers nested)
    out.push_str("],\"events\":[");
    let events = db.query(
        "SELECT id, layer_id, system_name, name, idempotent, idempotency_key, params_decl, calls_csv FROM events ORDER BY id",
        &[],
        |r| (r.int(0), r.int(1), r.text(2), r.text(3), r.int(4) != 0, r.text(5), r.text(6), r.text(7)),
    )?;
    for (i, (id, lid, sys_name, name, is_idem, idem_key, params, calls_csv)) in events.iter().enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"system_name\":{},\"name\":{},\"idempotent\":{},\"idempotency_key\":{},\"params_decl\":{},\"calls_csv\":{},\"handlers\":[",
            id, lid, json_escape_str(sys_name), json_escape_str(name), is_idem, json_escape_str(idem_key), json_escape_str(params), json_escape_str(calls_csv)
        ));
        let handlers = db.query(
            "SELECT id, state_name, calls_csv, spawns_csv, body_txt FROM event_handlers WHERE event_id = ? ORDER BY sort_order, id",
            &[BindVal::Int(*id)],
            |r| (r.int(0), r.text(1), r.text(2), r.text(3), r.text(4)),
        )?;
        for (hi, (hid, st, cl, sp, body_txt)) in handlers.iter().enumerate() {
            if hi > 0 { out.push(','); }
            out.push_str(&format!(
                "{{\"id\":{},\"state_name\":{},\"calls_csv\":{},\"spawns_csv\":{},\"body_txt\":{}}}",
                hid, json_escape_str(st), json_escape_str(cl), json_escape_str(sp), json_escape_str(body_txt)
            ));
        }
        out.push_str("]}");
    }

    // Delegations
    out.push_str("],\"delegations\":[");
    let dels = db.query(
        "SELECT id, from_layer_id, target_layer, item_kind, item_name, categories FROM delegations ORDER BY id",
        &[],
        |r| (r.int(0), r.int(1), r.text(2), r.text(3), r.text(4), r.text(5)),
    )?;
    for (i, (id, flid, tgt, kind, name, cats)) in dels.iter().enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"id\":{},\"from_layer_id\":{},\"target_layer\":{},\"item_kind\":{},\"item_name\":{},\"categories\":{}}}",
            id, flid, json_escape_str(tgt), json_escape_str(kind), json_escape_str(name), json_escape_str(cats)
        ));
    }

    out.push_str("]}");
    Ok(out)
}

/* ---- Minimal flat JSON object parser (zero external crates) ---- */

#[allow(dead_code)]
enum JsonVal {
    Str(String),
    Num(i64),
    Bool(bool),
    Null,
}

fn parse_json_object(s: &str) -> Result<HashMap<String, JsonVal>, String> {
    let bytes = s.as_bytes();
    let mut pos = 0;
    let skip_ws = |p: &mut usize| {
        while *p < bytes.len() && matches!(bytes[*p], b' ' | b'\t' | b'\r' | b'\n') {
            *p += 1;
        }
    };
    let parse_str = |p: &mut usize| -> Result<String, String> {
        skip_ws(p);
        if *p >= bytes.len() || bytes[*p] != b'"' {
            return Err("expected '\"' in JSON".to_string());
        }
        *p += 1;
        let mut out = String::new();
        while *p < bytes.len() {
            let c = bytes[*p];
            *p += 1;
            if c == b'"' {
                return Ok(out);
            }
            if c == b'\\' && *p < bytes.len() {
                let esc = bytes[*p];
                *p += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    other => out.push(other as char),
                }
            } else {
                out.push(c as char);
            }
        }
        Err("unterminated JSON string".to_string())
    };

    skip_ws(&mut pos);
    if pos >= bytes.len() || bytes[pos] != b'{' {
        return Err("expected JSON object".to_string());
    }
    pos += 1;
    let mut map = HashMap::new();
    loop {
        skip_ws(&mut pos);
        if pos < bytes.len() && bytes[pos] == b'}' {
            break;
        }
        let key = parse_str(&mut pos)?;
        skip_ws(&mut pos);
        if pos >= bytes.len() || bytes[pos] != b':' {
            return Err("expected ':' in JSON".to_string());
        }
        pos += 1;
        skip_ws(&mut pos);
        if pos >= bytes.len() {
            return Err("unexpected EOF in JSON".to_string());
        }
        let val = match bytes[pos] {
            b'"' => JsonVal::Str(parse_str(&mut pos)?),
            b't' => {
                pos += 4;
                JsonVal::Bool(true)
            }
            b'f' => {
                pos += 5;
                JsonVal::Bool(false)
            }
            b'n' => {
                pos += 4;
                JsonVal::Null
            }
            _ => {
                let start = pos;
                if bytes[pos] == b'-' {
                    pos += 1;
                }
                while pos < bytes.len() && bytes[pos].is_ascii_digit() {
                    pos += 1;
                }
                let n: i64 = s[start..pos].parse().map_err(|_| "invalid JSON number")?;
                JsonVal::Num(n)
            }
        };
        map.insert(key, val);
        skip_ws(&mut pos);
        if pos < bytes.len() && bytes[pos] == b',' {
            pos += 1;
        } else {
            break;
        }
    }
    Ok(map)
}

fn req_str(m: &HashMap<String, JsonVal>, k: &str) -> Result<String, String> {
    match m.get(k) {
        Some(JsonVal::Str(s)) => Ok(s.clone()),
        _ => Err(format!("missing string field '{}'", k)),
    }
}

fn opt_str(m: &HashMap<String, JsonVal>, k: &str) -> Option<String> {
    match m.get(k) {
        Some(JsonVal::Str(s)) => Some(s.clone()),
        _ => None,
    }
}

fn req_i64(m: &HashMap<String, JsonVal>, k: &str) -> Result<i64, String> {
    match m.get(k) {
        Some(JsonVal::Num(n)) => Ok(*n),
        _ => Err(format!("missing integer field '{}'", k)),
    }
}
