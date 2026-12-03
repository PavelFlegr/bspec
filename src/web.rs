use std::collections::HashMap;
use std::io::{ErrorKind, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use crate::ast::Spec;
use crate::db::{self, BindVal, Db};
use crate::layers;
use crate::optimize;
use crate::parser;
use crate::sema;
use crate::validate;
use crate::verify::{self, json_escape_str, VerifyFinding, VerifyOptions};

const UI_HTML: &str = include_str!("ui.html");

const MAX_HEADER_BYTES: usize = 64 * 1024;
const MAX_BODY_BYTES: usize = 4 * 1024 * 1024;
/// Bounds each socket write, and each read of a request that is still within its deadline.
const SOCKET_TIMEOUT: Duration = Duration::from_secs(10);
/// The whole request (headers and body) must arrive within this time. A per-read timeout
/// alone lets a client trickle one byte every few seconds and hold a connection slot
/// forever; enough such clients lock everyone else out (slowloris).
const REQUEST_DEADLINE: Duration = Duration::from_secs(15);
const MAX_OPEN_CONNECTIONS: usize = 64;
/// Largest `.bspec` source accepted by /api/import (the request body may be larger
/// because of JSON escaping).
const MAX_IMPORT_SOURCE_BYTES: usize = 1024 * 1024;
/// How long a connection waits for the DB thread before answering 503. Requests run one
/// at a time, so a slow verification would otherwise leave every caller hanging.
const REPLY_TIMEOUT: Duration = Duration::from_secs(30);

struct Request {
    method: String,
    path: String,
    /// Header names are lower-cased; values are trimmed.
    headers: Vec<(String, String)>,
    body: String,
}

impl Request {
    fn header(&self, name: &str) -> Option<&str> {
        self.headers.iter().find(|(n, _)| n == name).map(|(_, v)| v.as_str())
    }
}

struct Response {
    status: &'static str,
    content_type: &'static str,
    body: String,
}

impl Response {
    fn error(status: &'static str, message: &str) -> Self {
        Response {
            status,
            content_type: "application/json",
            body: format!("{{\"error\":{}}}", json_escape_str(message)),
        }
    }
}

/// A parsed request, when it was queued, and the channel its connection thread waits on.
struct DbJob {
    request: Request,
    queued_at: Instant,
    reply: mpsc::Sender<Response>,
}

pub fn run_server(db_path: &str, port: u16) -> Result<(), String> {
    let db = Db::open(db_path)?;
    db.seed_if_empty()?;

    let addr = format!("127.0.0.1:{}", port);
    let listener = TcpListener::bind(&addr).map_err(|e| format!("bind {} failed: {}", addr, e))?;
    let bound_port = listener.local_addr().map_err(|e| e.to_string())?.port();
    println!("bspec web UI running at http://127.0.0.1:{} (db: {})", bound_port, db_path);
    let _ = std::io::stdout().flush();

    // Connections are read on their own threads so an idle client cannot stall others,
    // but the SQLite handle is single-threaded: every request is executed here, in order.
    let (job_sender, job_receiver) = mpsc::channel::<DbJob>();
    let allowed_hosts = Arc::new(allowed_host_headers(bound_port));
    thread::spawn(move || accept_connections(listener, job_sender, allowed_hosts));

    let mut verify_cache = VerifyCache::default();
    for job in job_receiver {
        // The caller already got a 503 for a job that waited this long; running it now
        // would apply a write the client believes failed.
        if job.queued_at.elapsed() >= REPLY_TIMEOUT {
            continue;
        }
        let response = execute_request(&job.request, &db, &mut verify_cache);
        let _ = job.reply.send(response);
    }
    Ok(())
}

/// Host header values a browser sends for this server; anything else (e.g. a
/// DNS-rebinding attacker's domain) is rejected.
fn allowed_host_headers(port: u16) -> Vec<String> {
    let mut hosts = Vec::new();
    for name in ["localhost", "127.0.0.1", "[::1]"] {
        hosts.push(format!("{}:{}", name, port));
        if port == 80 {
            hosts.push(name.to_string());
        }
    }
    hosts
}

fn accept_connections(listener: TcpListener, jobs: mpsc::Sender<DbJob>, allowed_hosts: Arc<Vec<String>>) {
    let open_connections = Arc::new(AtomicUsize::new(0));
    for stream in listener.incoming() {
        let mut stream = match stream {
            Ok(s) => s,
            Err(e) => {
                eprintln!("accept error: {}", e);
                continue;
            }
        };
        if open_connections.load(Ordering::SeqCst) >= MAX_OPEN_CONNECTIONS {
            let _ = stream.set_write_timeout(Some(SOCKET_TIMEOUT));
            write_response(&mut stream, &Response::error("503 Service Unavailable", "too many open connections"));
            continue;
        }
        open_connections.fetch_add(1, Ordering::SeqCst);
        let jobs = jobs.clone();
        let allowed_hosts = Arc::clone(&allowed_hosts);
        let open_connections = Arc::clone(&open_connections);
        thread::spawn(move || {
            handle_connection(stream, &jobs, &allowed_hosts);
            open_connections.fetch_sub(1, Ordering::SeqCst);
        });
    }
}

fn handle_connection(mut stream: TcpStream, jobs: &mpsc::Sender<DbJob>, allowed_hosts: &[String]) {
    let _ = stream.set_read_timeout(Some(SOCKET_TIMEOUT));
    let _ = stream.set_write_timeout(Some(SOCKET_TIMEOUT));
    let request = match read_request(&mut stream) {
        Ok(Some(r)) => r,
        Ok(None) => return,
        Err(response) => {
            write_response(&mut stream, &response);
            return;
        }
    };
    let response = match reject_non_local_request(&request, allowed_hosts) {
        Some(rejection) => rejection,
        None => {
            let (reply_sender, reply_receiver) = mpsc::channel();
            let job = DbJob { request, queued_at: Instant::now(), reply: reply_sender };
            if jobs.send(job).is_err() {
                return;
            }
            match reply_receiver.recv_timeout(REPLY_TIMEOUT) {
                Ok(response) => response,
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    Response::error("503 Service Unavailable", "server is busy; try again later")
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    Response::error("500 Internal Server Error", "request handler failed")
                }
            }
        }
    };
    write_response(&mut stream, &response);
}

/// Runs one request against the DB; a panic in verification must not take the server down.
fn execute_request(request: &Request, db: &Db, verify_cache: &mut VerifyCache) -> Response {
    let outcome = panic::catch_unwind(AssertUnwindSafe(|| {
        let routed = if request.method == "GET" || request.method == "HEAD" {
            route(&request.method, &request.path, &request.body, db)?
        } else {
            apply_write(request, db)?
        };
        Ok::<_, String>(match routed {
            Routed::Html(page) => Response { status: "200 OK", content_type: "text/html", body: page },
            Routed::State => state_response(db, verify_cache, "")?,
            Routed::StateWith(extra_members) => state_response(db, verify_cache, &extra_members)?,
            Routed::NotFound(msg) => Response::error("404 Not Found", &msg),
        })
    }));
    match outcome {
        Ok(Ok(response)) => response,
        Ok(Err(msg)) => Response::error("400 Bad Request", &msg),
        Err(_) => {
            // The panic may have interrupted a transaction; never leave one open.
            let _ = db.exec("ROLLBACK;");
            Response::error("500 Internal Server Error", "internal error while handling request")
        }
    }
}

/// Runs a state-changing request in a transaction that is rolled back if the change leaves
/// the spec unparsable or its layers unresolvable (e.g. a layer refining itself, or a
/// `map` on a base resource). Such a write would break verification of every layer, not
/// just report a finding. A DB that was already broken stays editable so it can be repaired.
fn apply_write(request: &Request, db: &Db) -> Result<Routed, String> {
    let source_before = db.render_all_bspec()?;
    db.in_transaction(|| {
        let routed = route(&request.method, &request.path, &request.body, db)?;
        let source_after = db.render_all_bspec()?;
        if source_after != source_before {
            if let Err(e) = check_structure(&source_after) {
                if check_structure(&source_before).is_ok() {
                    return Err(format!("change rejected: the spec would no longer parse or resolve: {}", e));
                }
            }
        }
        Ok(routed)
    })
}

fn check_structure(source: &str) -> Result<(), String> {
    db::check_layer_views("db.bspec", || db::parse_source("db.bspec", source), db::ViewCheck::Structure)
}

fn state_response(db: &Db, verify_cache: &mut VerifyCache, extra_members: &str) -> Result<Response, String> {
    let mut body = build_state_json(db, verify_cache)?;
    if !extra_members.is_empty() {
        body.pop(); // the closing '}'
        body.push(',');
        body.push_str(extra_members);
        body.push('}');
    }
    Ok(Response { status: "200 OK", content_type: "application/json", body })
}

/// Reads one HTTP/1.1 request. `Ok(None)` means the client closed without sending anything.
fn read_request(stream: &mut TcpStream) -> Result<Option<Request>, Response> {
    let deadline = Instant::now() + REQUEST_DEADLINE;
    let mut buf = Vec::new();
    let mut chunk = [0u8; 8192];

    let header_end = loop {
        let n = read_some(stream, &mut chunk, deadline)?;
        if n == 0 {
            if buf.is_empty() {
                return Ok(None);
            }
            return Err(Response::error("400 Bad Request", "incomplete request headers"));
        }
        // Only rescan the newly read bytes (plus 3 bytes of overlap for a split terminator).
        let scan_from = buf.len().saturating_sub(3);
        buf.extend_from_slice(&chunk[..n]);
        if let Some(pos) = find_subslice(&buf[scan_from..], b"\r\n\r\n") {
            break scan_from + pos;
        }
        if buf.len() > MAX_HEADER_BYTES {
            return Err(Response::error("431 Request Header Fields Too Large", "request headers too large"));
        }
    };

    let mut body = buf.split_off(header_end + 4);
    let header_text = std::str::from_utf8(&buf[..header_end])
        .map_err(|_| Response::error("400 Bad Request", "request headers are not valid UTF-8"))?;
    let mut lines = header_text.split("\r\n");
    let request_line = lines.next().unwrap_or("");
    let mut parts = request_line.split_whitespace();
    let (Some(method), Some(target)) = (parts.next(), parts.next()) else {
        return Err(Response::error("400 Bad Request", "malformed request line"));
    };
    let path = target.split_once('?').map_or(target, |(p, _)| p);

    let mut headers = Vec::new();
    for line in lines {
        let Some((name, value)) = line.split_once(':') else {
            return Err(Response::error("400 Bad Request", "malformed header line"));
        };
        headers.push((name.trim().to_ascii_lowercase(), value.trim().to_string()));
    }

    if headers.iter().any(|(n, _)| n == "transfer-encoding") {
        return Err(Response::error("501 Not Implemented", "Transfer-Encoding is not supported; send Content-Length"));
    }
    let body_len = content_length(&headers)?;

    while body.len() < body_len {
        let n = read_some(stream, &mut chunk, deadline)?;
        if n == 0 {
            return Err(Response::error("400 Bad Request", "request body shorter than Content-Length"));
        }
        body.extend_from_slice(&chunk[..n]);
    }
    body.truncate(body_len);
    let body = String::from_utf8(body).map_err(|_| Response::error("400 Bad Request", "request body is not valid UTF-8"))?;

    Ok(Some(Request {
        method: method.to_string(),
        path: path.to_string(),
        headers,
        body,
    }))
}

/// One read that gives up at `deadline`, however the client paces its bytes.
fn read_some(stream: &mut TcpStream, chunk: &mut [u8], deadline: Instant) -> Result<usize, Response> {
    let timed_out = || Response::error("408 Request Timeout", "timed out reading request");
    let remaining = deadline.saturating_duration_since(Instant::now());
    if remaining.is_zero() {
        return Err(timed_out());
    }
    let _ = stream.set_read_timeout(Some(remaining.min(SOCKET_TIMEOUT)));
    match stream.read(chunk) {
        Ok(n) => Ok(n),
        Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => Err(timed_out()),
        Err(e) => Err(Response::error("400 Bad Request", &format!("read failed: {}", e))),
    }
}

/// Body length from Content-Length (0 when absent); oversize or malformed values are rejected.
fn content_length(headers: &[(String, String)]) -> Result<usize, Response> {
    let mut length: Option<usize> = None;
    for (name, value) in headers {
        if name != "content-length" {
            continue;
        }
        if value.is_empty() || !value.bytes().all(|b| b.is_ascii_digit()) {
            return Err(Response::error("400 Bad Request", "invalid Content-Length"));
        }
        // Digits-only values that overflow usize are simply "too large".
        let parsed: usize = value.parse().unwrap_or(usize::MAX);
        if length.is_some_and(|prev| prev != parsed) {
            return Err(Response::error("400 Bad Request", "conflicting Content-Length headers"));
        }
        length = Some(parsed);
    }
    let length = length.unwrap_or(0);
    if length > MAX_BODY_BYTES {
        return Err(Response::error("413 Payload Too Large", "request body too large"));
    }
    Ok(length)
}

/// Blocks cross-site use of the API: the Host must be this server (defeats DNS rebinding), and
/// state-changing requests must be JSON (forces a CORS preflight) with no Origin or our own.
fn reject_non_local_request(request: &Request, allowed_hosts: &[String]) -> Option<Response> {
    let host = request.header("host").unwrap_or("").to_ascii_lowercase();
    if !allowed_hosts.contains(&host) {
        return Some(Response::error("403 Forbidden", "invalid Host header"));
    }
    if request.method == "GET" || request.method == "HEAD" {
        return None;
    }
    let mime = request
        .header("content-type")
        .unwrap_or("")
        .split(';')
        .next()
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    if mime != "application/json" {
        return Some(Response::error(
            "415 Unsupported Media Type",
            "state-changing requests must use Content-Type: application/json",
        ));
    }
    if let Some(origin) = request.header("origin") {
        let origin = origin.to_ascii_lowercase();
        let same_origin = allowed_hosts.iter().any(|h| origin == format!("http://{}", h));
        if !same_origin {
            return Some(Response::error("403 Forbidden", "cross-origin request rejected"));
        }
    }
    None
}

/// Every response forbids framing: the studio's buttons replace or reset the whole DB, so
/// a page that framed it could trick a user into clicking them (clickjacking).
fn write_response(stream: &mut TcpStream, response: &Response) {
    let head = format!(
        "HTTP/1.1 {}\r\nContent-Type: {}; charset=utf-8\r\nContent-Length: {}\r\nX-Content-Type-Options: nosniff\r\nX-Frame-Options: DENY\r\nContent-Security-Policy: frame-ancestors 'none'\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",
        response.status,
        response.content_type,
        response.body.len()
    );
    let result = stream
        .write_all(head.as_bytes())
        .and_then(|_| stream.write_all(response.body.as_bytes()))
        .and_then(|_| stream.flush());
    if let Err(e) = result {
        eprintln!("http write error: {}", e);
    }
}

fn find_subslice(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

/// What a routed request produced. Responses that carry the spec state are rendered by the
/// caller, after a write's transaction has been checked and committed.
enum Routed {
    Html(String),
    /// The full state JSON.
    State,
    /// The full state JSON plus extra top-level members (`"key":value,...`).
    StateWith(String),
    NotFound(String),
}

/// `State` if the preceding UPDATE/DELETE by id hit a row, else 404.
fn changed_or_not_found(db: &Db) -> Routed {
    if db.changes() == 0 {
        Routed::NotFound("no row with that id".to_string())
    } else {
        Routed::State
    }
}

fn route(method: &str, path: &str, body: &str, db: &Db) -> Result<Routed, String> {
    if method == "GET" && (path == "/" || path == "/index.html") {
        return Ok(Routed::Html(UI_HTML.to_string()));
    }
    if method == "GET" && path == "/api/state" {
        return Ok(Routed::State);
    }
    if method == "POST" && path == "/api/reset" {
        db.reset_to_banking_example()?;
        return Ok(Routed::State);
    }
    if method == "POST" && path == "/api/optimize" {
        let changes = optimize_db_verified(db)?;
        let mut changes_json = String::from("\"opt_changes\":[");
        for (i, c) in changes.iter().enumerate() {
            if i > 0 { changes_json.push(','); }
            changes_json.push_str(&format!(
                "{{\"pass\":{},\"target\":{},\"description\":{}}}",
                json_escape_str(&c.pass),
                json_escape_str(&c.target),
                json_escape_str(&c.description)
            ));
        }
        changes_json.push(']');
        return Ok(Routed::StateWith(changes_json));
    }
    if method == "POST" && path == "/api/import" {
        let obj = parse_json_object(body)?;
        let bspec_src = req_str(&obj, "bspec")?;
        if bspec_src.len() > MAX_IMPORT_SOURCE_BYTES {
            return Err(format!("spec source is {} bytes; at most {} are accepted", bspec_src.len(), MAX_IMPORT_SOURCE_BYTES));
        }
        let spec = db::parse_source("import.bspec", &bspec_src)?;
        db.import_checked("import.bspec", &spec, || db::parse_source("import.bspec", &bspec_src))?;
        return Ok(Routed::State);
    }

    // ---- Layers ----
    if method == "POST" && path == "/api/layers" {
        let obj = parse_json_object(body)?;
        let name = req_str(&obj, "name")?;
        let parent = opt_str(&obj, "parent_name").filter(|s| !s.is_empty());
        let subsystem = opt_str(&obj, "subsystem").unwrap_or_else(|| "Payments".to_string());
        validate::identifier("name", &name)?;
        if let Some(p) = &parent {
            validate::identifier("parent_name", p)?;
        }
        validate::identifier("subsystem", &subsystem)?;
        if db.layer_count()? >= db::MAX_LAYERS {
            return Err(format!("at most {} layers are supported", db::MAX_LAYERS));
        }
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
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/layers/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid layer id")?;
        if method == "DELETE" {
            // Everything declared in the layer goes with it (ON DELETE CASCADE). Deleting a
            // layer that others refine is refused by the structure check of the write.
            db.execute("DELETE FROM layers WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(changed_or_not_found(db));
        }
    }

    // ---- Rules ----
    if method == "POST" && path == "/api/rules" {
        let obj = parse_json_object(body)?;
        let layer_id = req_i64(&obj, "layer_id")?;
        let name = req_str(&obj, "name")?;
        let rule_body = req_str(&obj, "body")?;
        validate::identifier("name", &name)?;
        validate::expression("body", &rule_body)?;
        db.execute(
            "INSERT INTO rules (layer_id, name, body) VALUES (?, ?, ?)",
            &[BindVal::Int(layer_id), BindVal::Text(&name), BindVal::Text(&rule_body)],
        )?;
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/rules/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid rule id")?;
        if method == "PUT" {
            let obj = parse_json_object(body)?;
            let name = req_str(&obj, "name")?;
            let rule_body = req_str(&obj, "body")?;
            validate::identifier("name", &name)?;
            validate::expression("body", &rule_body)?;
            db.execute(
                "UPDATE rules SET name = ?, body = ? WHERE id = ?",
                &[BindVal::Text(&name), BindVal::Text(&rule_body), BindVal::Int(id)],
            )?;
            return Ok(changed_or_not_found(db));
        }
        if method == "DELETE" {
            db.execute("DELETE FROM rules WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(changed_or_not_found(db));
        }
    }

    // ---- Resource States & Fields ----
    if method == "POST" && path == "/api/resource_states" {
        let obj = parse_json_object(body)?;
        let res_id = req_i64(&obj, "resource_id")?;
        let name = req_str(&obj, "name")?;
        let mapped_to = opt_str(&obj, "mapped_to").unwrap_or_default();
        validate::identifier("name", &name)?;
        validate::optional_identifier("mapped_to", &mapped_to)?;
        db.execute(
            "INSERT INTO resource_states (resource_id, name, mapped_to) VALUES (?, ?, ?)",
            &[BindVal::Int(res_id), BindVal::Text(&name), BindVal::Text(&mapped_to)],
        )?;
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/resource_states/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid state id")?;
        if method == "PUT" {
            let obj = parse_json_object(body)?;
            let name = req_str(&obj, "name")?;
            let mapped_to = opt_str(&obj, "mapped_to").unwrap_or_default();
            validate::identifier("name", &name)?;
            validate::optional_identifier("mapped_to", &mapped_to)?;
            db.execute(
                "UPDATE resource_states SET name = ?, mapped_to = ? WHERE id = ?",
                &[BindVal::Text(&name), BindVal::Text(&mapped_to), BindVal::Int(id)],
            )?;
            return Ok(changed_or_not_found(db));
        }
        if method == "DELETE" {
            db.execute("DELETE FROM resource_states WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(changed_or_not_found(db));
        }
    }

    if method == "POST" && path == "/api/resource_fields" {
        let obj = parse_json_object(body)?;
        let res_id = req_i64(&obj, "resource_id")?;
        let name = req_str(&obj, "name")?;
        let field_type = req_str(&obj, "field_type")?;
        validate::identifier("name", &name)?;
        validate::field_type(&field_type)?;
        db.execute(
            "INSERT INTO resource_fields (resource_id, name, field_type) VALUES (?, ?, ?)",
            &[BindVal::Int(res_id), BindVal::Text(&name), BindVal::Text(&field_type)],
        )?;
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/resource_fields/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid field id")?;
        if method == "DELETE" {
            db.execute("DELETE FROM resource_fields WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(changed_or_not_found(db));
        }
    }

    if method == "POST" && path == "/api/resource_indexes" {
        let obj = parse_json_object(body)?;
        let res_id = req_i64(&obj, "resource_id")?;
        let columns_csv = req_str(&obj, "columns_csv")?;
        validate::field_name_list("columns_csv", &columns_csv)?;
        let is_unique = match obj.get("is_unique") {
            Some(JsonVal::Bool(b)) => if *b { 1 } else { 0 },
            Some(JsonVal::Num(n)) => if *n != 0 { 1 } else { 0 },
            _ => 0,
        };
        db.execute(
            "INSERT INTO resource_indexes (resource_id, is_unique, columns_csv) VALUES (?, ?, ?)",
            &[BindVal::Int(res_id), BindVal::Int(is_unique), BindVal::Text(&columns_csv)],
        )?;
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/resource_indexes/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid index id")?;
        if method == "DELETE" {
            db.execute("DELETE FROM resource_indexes WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(changed_or_not_found(db));
        }
    }

    // ---- Systems ----
    if method == "POST" && path == "/api/systems" {
        let obj = parse_json_object(body)?;
        let layer_id = req_i64(&obj, "layer_id")?;
        let name = req_str(&obj, "name")?;
        let groups_csv = opt_str(&obj, "groups_csv").unwrap_or_default();
        validate::identifier("name", &name)?;
        validate::identifier_list("groups_csv", &groups_csv)?;
        db.execute(
            "INSERT INTO systems (layer_id, name, groups_csv) VALUES (?, ?, ?)",
            &[BindVal::Int(layer_id), BindVal::Text(&name), BindVal::Text(&groups_csv)],
        )?;
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/systems/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid system id")?;
        if method == "DELETE" {
            db.execute("DELETE FROM systems WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(changed_or_not_found(db));
        }
    }

    // ---- Action Faults, Calls & Branches ----
    if let Some(rest) = path.strip_prefix("/api/actions/") {
        if let Some(id_s) = rest.strip_suffix("/faults") {
            if method == "PUT" {
                let id: i64 = id_s.parse().map_err(|_| "invalid action id")?;
                let obj = parse_json_object(body)?;
                let faults_csv = opt_str(&obj, "faults_csv").unwrap_or_default();
                validate::identifier_list("faults_csv", &faults_csv)?;
                db.execute(
                    "UPDATE actions SET faults_csv = ? WHERE id = ?",
                    &[BindVal::Text(&faults_csv), BindVal::Int(id)],
                )?;
                return Ok(changed_or_not_found(db));
            }
        }
        if let Some(id_s) = rest.strip_suffix("/calls") {
            if method == "PUT" {
                let id: i64 = id_s.parse().map_err(|_| "invalid action id")?;
                let obj = parse_json_object(body)?;
                let calls_csv = opt_str(&obj, "calls_csv").unwrap_or_default();
                validate::qualified_name_list("calls_csv", &calls_csv)?;
                db.execute(
                    "UPDATE actions SET calls_csv = ? WHERE id = ?",
                    &[BindVal::Text(&calls_csv), BindVal::Int(id)],
                )?;
                return Ok(changed_or_not_found(db));
            }
        }
        if let Some(id_s) = rest.strip_suffix("/return_type") {
            if method == "PUT" {
                let id: i64 = id_s.parse().map_err(|_| "invalid action id")?;
                let obj = parse_json_object(body)?;
                let return_type = opt_str(&obj, "return_type").unwrap_or_default();
                validate::return_type(&return_type)?;
                db.execute(
                    "UPDATE actions SET return_type = ? WHERE id = ?",
                    &[BindVal::Text(&return_type), BindVal::Int(id)],
                )?;
                return Ok(changed_or_not_found(db));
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
                validate::optional_identifier("idempotency_key", &ikey)?;
                db.execute(
                    "UPDATE actions SET idempotent = ?, idempotency_key = ? WHERE id = ?",
                    &[BindVal::Int(val), BindVal::Text(&ikey), BindVal::Int(id)],
                )?;
                return Ok(changed_or_not_found(db));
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
        validate::identifier("category", &category)?;
        validate::subcode(&subcode)?;
        validate::identifier_list("spawns_csv", &spawns_csv)?;
        validate::statements("body_txt", &body_txt)?;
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
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/action_branches/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid branch id")?;
        if method == "PUT" {
            let obj = parse_json_object(body)?;
            let body_txt = opt_str(&obj, "body_txt").unwrap_or_default();
            validate::statements("body_txt", &body_txt)?;
            db.execute(
                "UPDATE action_branches SET body_txt = ? WHERE id = ?",
                &[BindVal::Text(&body_txt), BindVal::Int(id)],
            )?;
            return Ok(changed_or_not_found(db));
        }
        if method == "DELETE" {
            db.execute("DELETE FROM action_branches WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(changed_or_not_found(db));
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
                validate::optional_identifier("idempotency_key", &ikey)?;
                db.execute(
                    "UPDATE events SET idempotent = ?, idempotency_key = ? WHERE id = ?",
                    &[BindVal::Int(val), BindVal::Text(&ikey), BindVal::Int(id)],
                )?;
                return Ok(changed_or_not_found(db));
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
        validate::identifier("state_name", &state_name)?;
        validate::qualified_name_list("calls_csv", &calls_csv)?;
        validate::identifier_list("spawns_csv", &spawns_csv)?;
        validate::statements("body_txt", &body_txt)?;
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
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/event_handlers/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid event handler id")?;
        if method == "PUT" {
            let obj = parse_json_object(body)?;
            let body_txt = opt_str(&obj, "body_txt").unwrap_or_default();
            validate::statements("body_txt", &body_txt)?;
            db.execute(
                "UPDATE event_handlers SET body_txt = ? WHERE id = ?",
                &[BindVal::Text(&body_txt), BindVal::Int(id)],
            )?;
            return Ok(changed_or_not_found(db));
        }
        if method == "DELETE" {
            db.execute("DELETE FROM event_handlers WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(changed_or_not_found(db));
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
        validate::identifier("target_layer", &target_layer)?;
        validate::delegation_item(&item_kind, &item_name, &categories)?;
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
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/delegations/") {
        let id: i64 = id_s.parse().map_err(|_| "invalid delegation id")?;
        if method == "DELETE" {
            db.execute("DELETE FROM delegations WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(changed_or_not_found(db));
        }
    }

    Ok(Routed::NotFound("not found".to_string()))
}

/// Optimizes the DB spec and keeps the rewrite only if every layer still parses, resolves
/// and passes sema, and no layer gains a finding it did not have before.
fn optimize_db_verified(db: &Db) -> Result<Vec<optimize::OptChange>, String> {
    let original_src = db.render_all_bspec()?;
    let before = verify_all_layers(db, &original_src).map_err(|e| format!("cannot optimize: {}", e))?;
    let mut spec = Spec::default();
    parser::parse_into_spec("db.bspec", &original_src, &mut spec)?;
    let changes = optimize::optimize_spec(&mut spec);
    if changes.is_empty() {
        return Ok(changes);
    }
    db.replace_from_spec_if(&spec, || {
        let optimized_src = db.render_all_bspec()?;
        let after = verify_all_layers(db, &optimized_src).map_err(|e| format!("optimization rejected: {}", e))?;
        for (layer, after_findings) in &after {
            let before_findings = before
                .iter()
                .find(|(name, _)| name == layer)
                .map_or(&[][..], |(_, findings)| findings.as_slice());
            if let Some(f) = optimize::findings_introduced(before_findings, after_findings).first() {
                return Err(format!(
                    "optimization rejected: layer '{}' would gain [{}] {}: {}",
                    layer, f.kind, f.subject, f.message
                ));
            }
        }
        Ok(())
    })?;
    Ok(changes)
}

/// Findings per layer; an error if any layer fails to parse, resolve or pass sema.
fn verify_all_layers(db: &Db, all_src: &str) -> Result<Vec<(String, Vec<VerifyFinding>)>, String> {
    let mut per_layer = Vec::new();
    for layer in db.load_layers()? {
        let report = verify_layer_from_source(all_src, &layer.name);
        if let Some(err) = report.errors.first() {
            return Err(format!("layer '{}' has errors: {}", layer.name, err));
        }
        per_layer.push((layer.name, report.findings));
    }
    Ok(per_layer)
}

/* ---- Live Verification + Full State Serialization ---- */

#[derive(Clone)]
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

/// Verification reports for the spec as last rendered. Every state response used to
/// re-parse and re-verify every layer on the single DB thread, so with many layers even a
/// GET took seconds and held up all other requests. Reports depend only on the rendered
/// source, so they stay valid until a write changes it; comparing the whole source (not
/// a hash) makes a stale hit impossible.
#[derive(Default)]
struct VerifyCache {
    source: String,
    reports: HashMap<String, LayerVerifyReport>,
}

impl VerifyCache {
    fn report(&mut self, all_src: &str, layer_name: &str) -> LayerVerifyReport {
        if self.source != all_src {
            self.source = all_src.to_string();
            self.reports.clear();
        }
        self.reports
            .entry(layer_name.to_string())
            .or_insert_with(|| verify_layer_from_source(all_src, layer_name))
            .clone()
    }
}

fn build_state_json(db: &Db, verify_cache: &mut VerifyCache) -> Result<String, String> {
    let layers = db.load_layers()?;
    let layer_sources = layers.iter().map(|l| db.render_layer_bspec(l)).collect::<Result<Vec<_>, _>>()?;
    let all_bspec = layer_sources.concat();

    let mut out = String::from("{\"layers\":[");
    for (i, (l, layer_src)) in layers.iter().zip(&layer_sources).enumerate() {
        if i > 0 {
            out.push(',');
        }
        let report = verify_cache.report(&all_bspec, &l.name);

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

enum JsonVal {
    Str(String),
    Num(i64),
    Bool(bool),
    Null,
}

/// Parses a flat JSON object `{"key": scalar, ...}`. Values must be strings, integers,
/// booleans or null; anything else (nested values, fractions, trailing garbage) is an error.
fn parse_json_object(text: &str) -> Result<HashMap<String, JsonVal>, String> {
    let mut parser = JsonParser { text, pos: 0 };
    let mut map = HashMap::new();
    parser.expect_byte(b'{')?;
    if !parser.eat_byte(b'}') {
        loop {
            let key = parser.parse_string()?;
            parser.expect_byte(b':')?;
            let value = parser.parse_scalar()?;
            map.insert(key, value);
            if parser.eat_byte(b',') {
                continue;
            }
            parser.expect_byte(b'}')?;
            break;
        }
    }
    parser.skip_ws();
    if parser.pos != text.len() {
        return Err("unexpected trailing data after JSON object".to_string());
    }
    Ok(map)
}

struct JsonParser<'a> {
    text: &'a str,
    pos: usize,
}

impl JsonParser<'_> {
    fn bytes(&self) -> &[u8] {
        self.text.as_bytes()
    }

    fn peek(&self) -> Option<u8> {
        self.bytes().get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }

    fn eat_byte(&mut self, expected: u8) -> bool {
        self.skip_ws();
        if self.peek() == Some(expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        if self.eat_byte(expected) {
            Ok(())
        } else {
            Err(format!("expected '{}' in JSON at byte {}", expected as char, self.pos))
        }
    }

    fn parse_scalar(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'"') => Ok(JsonVal::Str(self.parse_string()?)),
            Some(b't') => self.parse_literal("true", JsonVal::Bool(true)),
            Some(b'f') => self.parse_literal("false", JsonVal::Bool(false)),
            Some(b'n') => self.parse_literal("null", JsonVal::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_integer(),
            Some(_) => Err(format!("unsupported JSON value at byte {}", self.pos)),
            None => Err("unexpected end of JSON".to_string()),
        }
    }

    fn parse_literal(&mut self, word: &str, value: JsonVal) -> Result<JsonVal, String> {
        if self.text[self.pos..].starts_with(word) {
            self.pos += word.len();
            Ok(value)
        } else {
            Err(format!("invalid JSON literal at byte {}", self.pos))
        }
    }

    fn parse_integer(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(format!("only integer JSON numbers are supported (byte {})", start));
        }
        let n: i64 = self.text[start..self.pos]
            .parse()
            .map_err(|_| format!("invalid JSON integer at byte {}", start))?;
        Ok(JsonVal::Num(n))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.peek() != Some(b'"') {
            return Err(format!("expected '\"' in JSON at byte {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        loop {
            // Copy the run of plain characters up to the next quote or escape. Both are
            // ASCII, so the slice boundaries always fall on UTF-8 character boundaries.
            let run_start = self.pos;
            while let Some(b) = self.peek() {
                if b == b'"' || b == b'\\' {
                    break;
                }
                if b < 0x20 {
                    return Err("unescaped control character in JSON string".to_string());
                }
                self.pos += 1;
            }
            out.push_str(&self.text[run_start..self.pos]);
            match self.peek() {
                Some(b'"') => {
                    self.pos += 1;
                    return Ok(out);
                }
                Some(b'\\') => {
                    self.pos += 1;
                    out.push(self.parse_escape()?);
                }
                _ => return Err("unterminated JSON string".to_string()),
            }
        }
    }

    /// Decodes the escape after a backslash, including `\uXXXX` surrogate pairs.
    fn parse_escape(&mut self) -> Result<char, String> {
        let Some(esc) = self.peek() else {
            return Err("unterminated JSON escape".to_string());
        };
        self.pos += 1;
        let ch = match esc {
            b'"' => '"',
            b'\\' => '\\',
            b'/' => '/',
            b'b' => '\u{08}',
            b'f' => '\u{0C}',
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'u' => {
                let first = self.parse_hex4()?;
                if (0xD800..0xDC00).contains(&first) {
                    if !self.text[self.pos..].starts_with("\\u") {
                        return Err("unpaired UTF-16 surrogate in JSON string".to_string());
                    }
                    self.pos += 2;
                    let second = self.parse_hex4()?;
                    if !(0xDC00..0xE000).contains(&second) {
                        return Err("invalid UTF-16 surrogate pair in JSON string".to_string());
                    }
                    let code = 0x10000 + ((first - 0xD800) << 10) + (second - 0xDC00);
                    char::from_u32(code).ok_or("invalid JSON \\u escape")?
                } else {
                    char::from_u32(first).ok_or("unpaired UTF-16 surrogate in JSON string")?
                }
            }
            _ => return Err(format!("invalid JSON escape '\\{}'", esc as char)),
        };
        Ok(ch)
    }

    fn parse_hex4(&mut self) -> Result<u32, String> {
        let digits = self.text.get(self.pos..self.pos + 4).ok_or("truncated JSON \\u escape")?;
        if !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("invalid JSON \\u escape".to_string());
        }
        self.pos += 4;
        Ok(u32::from_str_radix(digits, 16).map_err(|_| "invalid JSON \\u escape")?)
    }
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
