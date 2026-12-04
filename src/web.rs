use std::collections::HashMap;
use std::io::{self, ErrorKind, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering};
use std::sync::mpsc;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use crate::db::{self, BindVal, Db};
use crate::optimize::OptChange;
use crate::validate;
use crate::verify::{json_escape_str, VerifyFinding};

mod import;
mod json;
mod optimization;
mod references;
mod structure;
mod verifier;
use import::PreparedImport;
use json::{opt_nullable_str, opt_str, parse_json_object, req_i64, req_str, JsonVal};
use optimization::{NotApplied, NotPrepared, PreparedOptimization};
use references::{MemberKind, SpecReferences};
use structure::RenderedLayers;
use verifier::{LayerReport, SourceVersion, VerifyService};

const UI_HTML: &str = include_str!("ui.html");

const MAX_HEADER_BYTES: usize = 64 * 1024;
const MAX_BODY_BYTES: usize = 4 * 1024 * 1024;
/// Bounds each socket read and write within the request and response deadlines.
const SOCKET_TIMEOUT: Duration = Duration::from_secs(10);
/// The whole request (headers and body) must arrive within this time. A per-read timeout
/// alone lets a client trickle one byte every few seconds and hold a connection slot
/// forever; enough such clients lock everyone else out (slowloris).
const REQUEST_DEADLINE: Duration = Duration::from_secs(15);
/// The same for the response: a client that reads a large response a few bytes at a time
/// is cut off after this long, freeing its connection slot.
const RESPONSE_DEADLINE: Duration = Duration::from_secs(20);
/// Write budget for a 503 sent directly on the accept thread when all connection slots are
/// full: short enough that zero-window sockets cannot stall the accept loop.
const REJECT_DEADLINE: Duration = Duration::from_millis(50);
const MAX_OPEN_CONNECTIONS: usize = 64;
/// Largest `.bspec` source accepted by /api/import (the request body may be larger
/// because of JSON escaping).
const MAX_IMPORT_SOURCE_BYTES: usize = 1024 * 1024;
/// How long a request waits for the DB thread to start it. A request still queued after
/// this is withdrawn and answered 503: it never runs, so retrying it is safe.
const QUEUE_WAIT: Duration = Duration::from_secs(30);
/// How long a connection waits for a request the DB thread has started. A started write
/// may commit at any moment, so after this the answer is 504 "result unknown", never 503.
const RUNNING_REQUEST_WAIT: Duration = Duration::from_secs(120);
/// How long a state response waits for the verification of the layer the client shows;
/// after that the layer is reported as "pending" and the client asks again.
const VERIFY_WAIT: Duration = Duration::from_secs(5);
/// Findings of the shown layer included in a state response (`finding_count` has the total).
const MAX_FINDINGS_PER_RESPONSE: usize = 50;

struct Request {
    method: String,
    path: String,
    /// The `layer` query parameter: the layer whose verification details the client shows.
    shown_layer: Option<String>,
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

/// What the DB thread produced for a request. Spec state is finished (verification added)
/// by the connection thread, so the DB thread never waits for the verifier: a write
/// commits and is answered without re-verifying anything.
enum Reply {
    Done(Response),
    State(StateReply),
    /// The current spec version (for `DbTask::CurrentVersion`).
    Version(SourceVersion),
    /// The current `state_seq` (for `DbTask::CurrentStateSeq`).
    StateSeq(u64),
}

/// Work for the DB thread.
enum DbTask {
    /// An HTTP request routed against the DB.
    Http(Request),
    /// Read-only: the current rendered spec.
    CurrentVersion,
    /// Read-only: the `state_seq` of the current spec.
    CurrentStateSeq,
    /// Store an optimization prepared off the DB thread (`None`: nothing to change), if the
    /// spec is still the one it was prepared from; answered with the state (`shown_layer` as
    /// for a request) and the changes made.
    ApplyOptimization { prepared: Option<Box<PreparedOptimization>>, shown_layer: Option<String> },
    /// Store an import checked off the DB thread (unless `base` says it must not overwrite
    /// writes made since); answered with the state.
    ApplyImport { prepared: Box<PreparedImport>, shown_layer: Option<String>, base: ImportBase },
}

/// Lifecycle of a queued request, shared by its connection and the DB thread. Exactly one
/// side wins the transition out of `QUEUED`, so a request the connection gave up on can
/// never run, and one that started is never reported as "not applied".
const QUEUED: u8 = 0;
const STARTED: u8 = 1;
const WITHDRAWN: u8 = 2;

struct DbJob {
    task: DbTask,
    lifecycle: Arc<AtomicU8>,
    reply: mpsc::Sender<Reply>,
}

pub fn run_server(db_path: &str, port: u16) -> Result<(), String> {
    let db = Db::open(db_path)?;
    db.seed_if_new()?;

    let addr = format!("127.0.0.1:{}", port);
    let listener = TcpListener::bind(&addr).map_err(|e| format!("bind {} failed: {}", addr, e))?;
    let bound_port = listener.local_addr().map_err(|e| e.to_string())?.port();
    println!("bspec web UI running at http://127.0.0.1:{} (db: {})", bound_port, db_path);
    let _ = std::io::stdout().flush();

    // Connections are read on their own threads so an idle client cannot stall others,
    // but the SQLite handle is single-threaded: every request is executed here, in order.
    let (job_sender, job_receiver) = mpsc::channel::<DbJob>();
    let allowed_hosts = Arc::new(allowed_host_headers(bound_port));
    let verifier = VerifyService::start();
    thread::spawn(move || accept_connections(listener, job_sender, allowed_hosts, verifier));

    let mut state_cache = StateCache::default();
    for job in job_receiver {
        if job.lifecycle.compare_exchange(QUEUED, STARTED, Ordering::SeqCst, Ordering::SeqCst).is_err() {
            continue; // withdrawn: its client was told it did not run
        }
        let reply = run_db_task(job.task, &db, &mut state_cache);
        let _ = job.reply.send(reply);
    }
    Ok(())
}

/// Runs one task on the DB thread, as one transaction: a task that writes holds the write
/// lock from before it looks at the DB until it commits, and one that reads sees a single
/// DB version. Writes of other processes (`bspec-rs load`) are therefore either seen by the
/// whole task or wait until it ends; none can slip in between a write's checks and the
/// write itself.
///
/// A panic must not take the server down: it is answered 500, and the transaction rolled back.
fn run_db_task(task: DbTask, db: &Db, state_cache: &mut StateCache) -> Reply {
    #[cfg(test)]
    state_cache.test_hooks.run_before_transaction();
    // Lock contention earlier tasks hit says nothing about this one (see `db_error_response`).
    db.take_contention();
    let writes = task.writes();
    let begun = if writes { db.begin_write() } else { db.begin_read() };
    if let Err(e) = begun {
        return Reply::Done(db_error_response("500 Internal Server Error", &e, db));
    }
    // What clients were told before the task, put back if its transaction is thrown away.
    let published = state_cache.published();
    let outcome = panic::catch_unwind(AssertUnwindSafe(|| {
        // Inside the transaction: a commit by another connection after this check would have
        // to wait for the transaction to end.
        if let Err(e) = state_cache.notice_external_writes(db) {
            return Reply::Done(db_error_response("500 Internal Server Error", &e, db));
        }
        #[cfg(test)]
        state_cache.test_hooks.run_inside_transaction();
        match task {
            DbTask::Http(request) => execute_request(&request, db, state_cache),
            DbTask::CurrentVersion => current_version(db, state_cache),
            DbTask::CurrentStateSeq => current_state_seq(db, state_cache),
            DbTask::ApplyOptimization { prepared, shown_layer } => apply_optimization(&prepared, shown_layer.as_deref(), db, state_cache),
            DbTask::ApplyImport { prepared, shown_layer, base } => apply_import(&prepared, shown_layer.as_deref(), base, db, state_cache),
        }
    }));
    let reply = match outcome {
        Ok(reply) => reply,
        Err(_) => {
            db.rollback();
            state_cache.discard_task(published);
            return Reply::Done(Response::error("500 Internal Server Error", "internal error while handling request"));
        }
    };
    if !reply.succeeded() {
        // A refused write rolled its changes back already; this only ends the transaction.
        db.rollback();
        return reply;
    }
    match db.commit() {
        Ok(()) => reply,
        Err(e) => {
            // Not committed, so the snapshot taken after the write shows a spec that is not
            // stored, and the `state_seq` it took must not count as a change.
            db.rollback();
            state_cache.discard_task(published);
            Reply::Done(db_error_response("500 Internal Server Error", &e, db))
        }
    }
}

/// An error response for a failed task; `status` unless another connection held a lock the
/// request needed. Then the whole request was rolled back (or never started), so it is a
/// 503: "not applied, retry", as for a request the server was too busy to start.
///
/// Contention is asked of `db`, never read from `message`: validation errors quote the
/// request (a rule named "x [lock contention]"), which must not turn a 400 into a 503.
fn db_error_response(status: &'static str, message: &str, db: &Db) -> Response {
    if db.take_contention() {
        Response::error(
            "503 Service Unavailable",
            &format!("the database is locked by another process; the request was not applied, try again later ({})", message),
        )
    } else {
        Response::error(status, message)
    }
}

impl DbTask {
    /// Whether the task may write to the DB (and so needs the write lock for its whole run).
    fn writes(&self) -> bool {
        match self {
            DbTask::Http(request) => !matches!(request.method.as_str(), "GET" | "HEAD"),
            DbTask::CurrentVersion | DbTask::CurrentStateSeq => false,
            DbTask::ApplyOptimization { .. } | DbTask::ApplyImport { .. } => true,
        }
    }
}

impl Reply {
    /// Whether the task did what it was asked; anything else is rolled back.
    fn succeeded(&self) -> bool {
        match self {
            Reply::Done(response) => response.status.starts_with('2'),
            Reply::State(_) | Reply::Version(_) | Reply::StateSeq(_) => true,
        }
    }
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

fn accept_connections(
    listener: TcpListener,
    jobs: mpsc::Sender<DbJob>,
    allowed_hosts: Arc<Vec<String>>,
    verifier: VerifyService,
) {
    let open_connections = Arc::new(AtomicUsize::new(0));
    for stream in listener.incoming() {
        let stream = match stream {
            Ok(s) => s,
            Err(e) => {
                eprintln!("accept error: {}", e);
                continue;
            }
        };
        if open_connections.load(Ordering::SeqCst) >= MAX_OPEN_CONNECTIONS {
            write_503_and_close(stream);
            continue;
        }
        let slot = ConnectionSlot::take(&open_connections);
        let jobs = jobs.clone();
        let allowed_hosts = Arc::clone(&allowed_hosts);
        let verifier = verifier.clone();
        // Dropping the unspawned closure on OS thread-creation failure (`EAGAIN`) releases
        // `slot` and closes `stream` instead of panicking the accept thread.
        if let Err(e) = thread::Builder::new().name("bspec-http".into()).spawn(move || {
            let _slot = slot;
            handle_connection(stream, &jobs, &allowed_hosts, &verifier);
        }) {
            eprintln!("failed to spawn connection thread: {}", e);
        }
    }
}

/// One of the `MAX_OPEN_CONNECTIONS` slots, held by a connection thread. It is given back
/// when dropped, so also when the thread panics (or cannot be started): a slot given back
/// only after `handle_connection` returned leaked on every panic, until no slot was left.
struct ConnectionSlot {
    open_connections: Arc<AtomicUsize>,
}

impl ConnectionSlot {
    fn take(open_connections: &Arc<AtomicUsize>) -> Self {
        open_connections.fetch_add(1, Ordering::SeqCst);
        ConnectionSlot { open_connections: Arc::clone(open_connections) }
    }
}

impl Drop for ConnectionSlot {
    fn drop(&mut self) {
        self.open_connections.fetch_sub(1, Ordering::SeqCst);
    }
}

fn handle_connection(mut stream: TcpStream, jobs: &mpsc::Sender<DbJob>, allowed_hosts: &[String], verifier: &VerifyService) {
    let _ = stream.set_read_timeout(Some(SOCKET_TIMEOUT));
    let request = match read_request(&mut stream) {
        Ok(Some(r)) => r,
        Ok(None) => return,
        Err(response) => {
            write_response(&mut stream, &response);
            return;
        }
    };
    // A HEAD response has the headers a GET would have, but no body.
    let is_head = request.method == "HEAD";
    let response = match reject_non_local_request(&request, allowed_hosts) {
        Some(rejection) => rejection,
        // Served here, not by the DB thread: the page is static, so it must load while the
        // DB is locked by another process or busy with a long task.
        None if is_ui_page(&request) => Response { status: "200 OK", content_type: "text/html", body: UI_HTML.to_string() },
        None if request.method == "POST" && request.path == "/api/optimize" => optimize(request, jobs, verifier),
        None if request.method == "POST" && request.path == "/api/import" => import_spec(request, jobs, verifier),
        None => finish(run_on_db_thread(DbTask::Http(request), jobs, QUEUE_WAIT, RUNNING_REQUEST_WAIT), verifier),
    };
    write_response_by(&mut stream, &response, !is_head, Instant::now() + RESPONSE_DEADLINE);
}

/// Whether `request` asks for the studio page (HEAD is answered like GET).
fn is_ui_page(request: &Request) -> bool {
    matches!(request.method.as_str(), "GET" | "HEAD") && matches!(request.path.as_str(), "/" | "/index.html")
}

fn finish(reply: Reply, verifier: &VerifyService) -> Response {
    match reply {
        Reply::Done(response) => response,
        Reply::State(state) => state.finish(verifier),
        Reply::Version(_) | Reply::StateSeq(_) => Response::error("500 Internal Server Error", "unexpected reply"),
    }
}

/// `/api/optimize`: prepared on this connection thread from a snapshot of the spec, then
/// applied by the DB thread (see `optimization`), so other requests are not held up.
fn optimize(request: Request, jobs: &mpsc::Sender<DbJob>, verifier: &VerifyService) -> Response {
    let version = match run_on_db_thread(DbTask::CurrentVersion, jobs, QUEUE_WAIT, RUNNING_REQUEST_WAIT) {
        Reply::Version(version) => version,
        other => return finish(other, verifier),
    };
    // The rewrite and its checks run the whole pipeline; a bug there is answered 500 (and
    // releases the optimization slot as it unwinds) instead of ending the connection unanswered.
    let prepared = panic::catch_unwind(AssertUnwindSafe(|| optimization::prepare(&version.source, &version.layer_names)));
    let prepared = match prepared {
        Ok(Ok(prepared)) => prepared.map(Box::new),
        Ok(Err(NotPrepared::Busy)) => {
            return Response::error("503 Service Unavailable", "another optimization is running; nothing was changed, try again later")
        }
        Ok(Err(NotPrepared::Rejected(message))) => return Response::error("400 Bad Request", &message),
        Err(_) => return Response::error("500 Internal Server Error", "internal error while optimizing; nothing was changed"),
    };
    let task = DbTask::ApplyOptimization { prepared, shown_layer: request.shown_layer };
    finish(run_on_db_thread(task, jobs, QUEUE_WAIT, RUNNING_REQUEST_WAIT), verifier)
}

/// `/api/import`: checked on a worker within `import::IMPORT_CHECK_BUDGET` (see `import`),
/// then stored by the DB thread, so a huge import neither holds up other requests nor
/// runs without a deadline. Other writes are served while it is checked; see `ImportBase`
/// for what becomes of them.
fn import_spec(request: Request, jobs: &mpsc::Sender<DbJob>, verifier: &VerifyService) -> Response {
    let (source, client_base) = match import_request(&request.body) {
        Ok(parts) => parts,
        Err(message) => return Response::error("400 Bad Request", &message),
    };
    let base = match client_base {
        Some(base) => base,
        None => match run_on_db_thread(DbTask::CurrentStateSeq, jobs, QUEUE_WAIT, RUNNING_REQUEST_WAIT) {
            Reply::StateSeq(seq) => ImportBase::CheckStartedAt(seq),
            other => return finish(other, verifier),
        },
    };
    let prepared = match import::prepare(source, import::IMPORT_CHECK_BUDGET) {
        Ok(prepared) => Box::new(prepared),
        Err(import::NotPrepared::Busy) => {
            return Response::error("503 Service Unavailable", "another import is being checked; nothing was changed, try again later")
        }
        Err(import::NotPrepared::Rejected(message)) => return Response::error("400 Bad Request", &message),
        Err(import::NotPrepared::OverBudget(message)) => return Response::error("422 Unprocessable Entity", &message),
    };
    let task = DbTask::ApplyImport { prepared, shown_layer: request.shown_layer, base };
    finish(run_on_db_thread(task, jobs, QUEUE_WAIT, RUNNING_REQUEST_WAIT), verifier)
}

/// What an import replaces. Checking it takes a while, and writes made meanwhile are
/// acknowledged with 200, so replacing them silently would lose edits their authors saw
/// succeed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ImportBase {
    /// The client sent the `state_seq` and `server_id` of the spec it based the import on
    /// (the studio: the one it pre-filled the import dialog from). If any write happened
    /// since, or the server restarted (its `state_seq` counts from 1 again), the import is
    /// refused (409) rather than overwriting it.
    ClientSaw { state_seq: u64, server_id: u64 },
    /// The client sent no base (an API client replacing the spec): the import replaces the
    /// spec whatever was written meanwhile, and the response counts those writes
    /// (`"overwritten_writes"`), the `state_seq` steps since checking started.
    CheckStartedAt(u64),
}

/// The `.bspec` source of an import request body (`{"bspec": "...", "base_state_seq": n,
/// "base_server_id": n}`, the base optional but both or neither) and the client's base.
fn import_request(body: &str) -> Result<(String, Option<ImportBase>), String> {
    let members = parse_json_object(body)?;
    let source = req_str(&members, "bspec")?;
    if source.len() > MAX_IMPORT_SOURCE_BYTES {
        return Err(format!("spec source is {} bytes; at most {} are accepted", source.len(), MAX_IMPORT_SOURCE_BYTES));
    }
    let optional_count = |key: &str| match members.get(key) {
        None | Some(JsonVal::Null) => Ok(None),
        Some(JsonVal::Num(n)) if *n >= 0 => Ok(Some(*n as u64)),
        Some(_) => Err(format!("'{}' must be a non-negative integer", key)),
    };
    // Both or neither: ignoring one would replace the spec unchecked (or checked against the
    // wrong state) while the client believes it asked for the check.
    let base = match (optional_count("base_state_seq")?, optional_count("base_server_id")?) {
        (Some(state_seq), Some(server_id)) => Some(ImportBase::ClientSaw { state_seq, server_id }),
        // A server id alone names no state to compare with.
        (None, Some(_)) => return Err("'base_server_id' needs 'base_state_seq'".to_string()),
        // A sequence number alone is ambiguous: after a restart the new server counts from 1
        // again, so an old client's number could match a state it never saw.
        (Some(_), None) => return Err("'base_state_seq' needs 'base_server_id'".to_string()),
        (None, None) => None,
    };
    Ok((source, base))
}

/// Queues `request` for the DB thread and waits for its reply, keeping the contract that a
/// 503 means "not applied, retry" and anything after the request started is its real
/// result (or a 504 that never invites a blind retry).
fn run_on_db_thread(task: DbTask, jobs: &mpsc::Sender<DbJob>, queue_wait: Duration, running_wait: Duration) -> Reply {
    let lifecycle = Arc::new(AtomicU8::new(QUEUED));
    let (reply_sender, reply_receiver) = mpsc::channel();
    let job = DbJob { task, lifecycle: Arc::clone(&lifecycle), reply: reply_sender };
    if jobs.send(job).is_err() {
        return Reply::Done(Response::error("500 Internal Server Error", "request handler is gone"));
    }
    let handler_failed = || Reply::Done(Response::error("500 Internal Server Error", "request handler failed"));
    match reply_receiver.recv_timeout(queue_wait) {
        Ok(reply) => return reply,
        Err(mpsc::RecvTimeoutError::Disconnected) => return handler_failed(),
        Err(mpsc::RecvTimeoutError::Timeout) => {}
    }
    if lifecycle.compare_exchange(QUEUED, WITHDRAWN, Ordering::SeqCst, Ordering::SeqCst).is_ok() {
        return Reply::Done(Response::error(
            "503 Service Unavailable",
            "server is busy; the request was not applied, try again later",
        ));
    }
    match reply_receiver.recv_timeout(running_wait) {
        Ok(reply) => reply,
        Err(mpsc::RecvTimeoutError::Disconnected) => handler_failed(),
        Err(mpsc::RecvTimeoutError::Timeout) => Reply::Done(Response::error(
            "504 Gateway Timeout",
            "the request was accepted but is still running, so its result is unknown; reload the spec to see whether it was applied before repeating it",
        )),
    }
}

/// Runs one request against the DB (in the transaction `run_db_task` opened for it).
fn execute_request(request: &Request, db: &Db, state_cache: &mut StateCache) -> Reply {
    let outcome = (|| {
        let routed = if request.method == "GET" || request.method == "HEAD" {
            // HEAD is answered like GET; the connection thread leaves the body out.
            route("GET", &request.path, &request.body, db, None)?
        } else {
            apply_write(request, db, state_cache)?
        };
        Ok::<_, String>(match routed {
            Routed::State => Reply::State(state_cache.state(db, request.shown_layer.as_deref(), String::new())?),
            Routed::NotFound(msg) => Reply::Done(Response::error("404 Not Found", &msg)),
            Routed::Conflict(msg) => Reply::Done(Response::error("409 Conflict", &msg)),
        })
    })();
    outcome.unwrap_or_else(|msg| Reply::Done(db_error_response("400 Bad Request", &msg, db)))
}

/// Runs a state-changing request in a transaction that is rolled back if the change breaks
/// the structure of a layer view (see `structure`). The spec as it was before is the one the
/// last state snapshot rendered; the spec after the write becomes the next snapshot, so a
/// write renders the spec only once.
fn apply_write(request: &Request, db: &Db, state_cache: &mut StateCache) -> Result<Routed, String> {
    let before = state_cache.snapshot(db)?;
    // Forgotten while the write runs: a panic in it leaves the DB in an unknown state.
    state_cache.forget_snapshot();
    let outcome = db.in_transaction(|| {
        let routed = route(&request.method, &request.path, &request.body, db, Some(&before.references))?;
        let mut after = RenderedLayers::read(db)?;
        structure::check_write(&before.rendered, &mut after)?;
        Ok((routed, after))
    });
    match outcome {
        Ok((routed, after)) => {
            state_cache.snapshot = Some(state_cache.snapshot_of(db, after)?);
            Ok(routed)
        }
        Err(error) => {
            // Rolled back, so the snapshot still shows the DB (and what is known about its
            // views): the next write need not render the spec or resolve views again, and
            // `state_seq` does not move for a write that changed nothing.
            state_cache.snapshot = Some(before);
            Err(error)
        }
    }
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
    let (path, query) = target.split_once('?').unwrap_or((target, ""));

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
        shown_layer: query_param(query, "layer"),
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

/// The percent-decoded value of `name` in a URL query string (`a=1&layer=x`).
fn query_param(query: &str, name: &str) -> Option<String> {
    query
        .split('&')
        .filter_map(|pair| pair.split_once('='))
        .find(|(key, _)| *key == name)
        .map(|(_, value)| percent_decode(value))
}

/// Decodes `%XX` escapes and `+`; malformed escapes are kept as they are.
fn percent_decode(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let escaped = bytes.get(i + 1..i + 3).and_then(|hex| std::str::from_utf8(hex).ok()).and_then(|hex| u8::from_str_radix(hex, 16).ok());
        match (bytes[i], escaped) {
            (b'%', Some(byte)) => {
                out.push(byte);
                i += 3;
            }
            (b'+', _) => {
                out.push(b' ');
                i += 1;
            }
            (byte, _) => {
                out.push(byte);
                i += 1;
            }
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn write_response(stream: &mut TcpStream, response: &Response) {
    write_response_by(stream, response, true, Instant::now() + RESPONSE_DEADLINE);
}

/// Rejects an excess connection on the accept thread with a bounded 50ms write timeout and
/// immediate shutdown so stalled/zero-window clients cannot block new accepts.
fn write_503_and_close(mut stream: TcpStream) {
    let busy = Response::error("503 Service Unavailable", "too many open connections");
    write_response_by(&mut stream, &busy, true, Instant::now() + REJECT_DEADLINE);
    let _ = stream.shutdown(Shutdown::Both);
}

/// Writes the response, giving up at `deadline`: per-write timeouts alone let a client that
/// reads a few bytes at a time hold its connection slot for as long as it likes.
/// Every response forbids framing and external script/style/connect origins: the studio UI
/// is self-contained, and framing could trick a user into replacing or resetting the DB.
/// Without `with_body` (a HEAD request) the body is left out; `Content-Length` still gives
/// its size, as for the GET.
fn write_response_by(stream: &mut TcpStream, response: &Response, with_body: bool, deadline: Instant) {
    let head = format!(
        "HTTP/1.1 {}\r\nContent-Type: {}; charset=utf-8\r\nContent-Length: {}\r\nX-Content-Type-Options: nosniff\r\nX-Frame-Options: DENY\r\nContent-Security-Policy: frame-ancestors 'none'; default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; connect-src 'self'\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",
        response.status,
        response.content_type,
        response.body.len()
    );
    let body: &[u8] = if with_body { response.body.as_bytes() } else { &[] };
    let result = write_all_by(stream, head.as_bytes(), deadline)
        .and_then(|_| write_all_by(stream, body, deadline))
        .and_then(|_| stream.flush());
    if let Err(e) = result {
        eprintln!("http write error: {}", e);
        let _ = stream.shutdown(Shutdown::Both);
    }
}

fn write_all_by(stream: &mut TcpStream, mut bytes: &[u8], deadline: Instant) -> io::Result<()> {
    while !bytes.is_empty() {
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Err(io::Error::new(ErrorKind::TimedOut, "response deadline passed"));
        }
        stream.set_write_timeout(Some(remaining.min(SOCKET_TIMEOUT)))?;
        match stream.write(bytes) {
            Ok(0) => return Err(io::Error::new(ErrorKind::WriteZero, "connection closed")),
            Ok(n) => bytes = &bytes[n..],
            Err(e) if e.kind() == ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

fn find_subslice(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

/// What a routed request produced. Responses that carry the spec state are rendered by the
/// caller, after a write's transaction has been checked and committed.
enum Routed {
    /// The full state JSON.
    State,
    NotFound(String),
    /// The request conflicts with the current spec (409); nothing was changed.
    Conflict(String),
}

/// The id in a resource path (`/api/rules/<id>`). Anything else names no resource: 404.
fn path_id(text: &str) -> Option<i64> {
    text.parse().ok()
}

fn no_such(what: &str) -> Routed {
    Routed::NotFound(format!("no {} with that id", what))
}

/// `State` if the preceding UPDATE/DELETE by id hit a row, else 404.
fn changed_or_not_found(db: &Db) -> Routed {
    if db.changes() == 0 {
        Routed::NotFound("no row with that id".to_string())
    } else {
        Routed::State
    }
}

/// Whether action row `id` is a `refine action` (`None`: no such row).
fn is_refinement(db: &Db, id: i64) -> Result<Option<bool>, String> {
    Ok(db.query("SELECT is_refinement FROM actions WHERE id = ?", &[BindVal::Int(id)], |r| r.int(0) != 0)?.into_iter().next())
}

/// Parses and validates `{param}` placeholders in an HTTP path, returning `(normalized_shape, placeholders)`
/// where every `{param}` in `normalized_shape` is replaced by `{}`.
fn parse_http_path_template(path: &str) -> Result<(String, Vec<String>), String> {
    let mut norm_path = String::new();
    let mut placeholders = Vec::new();
    let mut chars = path.chars();
    while let Some(ch) = chars.next() {
        if ch == '}' {
            return Err(format!("HTTP path {:?} has unbalanced '{{...}}' braces", path));
        }
        if ch != '{' {
            norm_path.push(ch);
            continue;
        }
        let mut pname = String::new();
        let mut closed = false;
        for inner in chars.by_ref() {
            if inner == '{' {
                return Err(format!("HTTP path {:?} has unbalanced '{{...}}' braces", path));
            }
            if inner == '}' {
                closed = true;
                break;
            }
            pname.push(inner);
        }
        if !closed {
            return Err(format!("HTTP path {:?} has unbalanced '{{...}}' braces", path));
        }
        if pname.is_empty() {
            return Err(format!("HTTP path {:?} has an empty '{{}}' parameter placeholder", path));
        }
        validate::identifier("HTTP path parameter", &pname)
            .map_err(|_| format!("HTTP path parameter '{{{}}}' in {:?} is not a valid identifier", pname, path))?;
        if placeholders.contains(&pname) {
            return Err(format!("duplicate HTTP path parameter '{{{}}}' in {:?}", pname, path));
        }
        norm_path.push_str("{}");
        placeholders.push(pname);
    }
    Ok((norm_path, placeholders))
}

/// Checks `{param}` placeholders against a base action's stored `params_decl` (`name: type, ...`),
/// catching unknown or `bool` path parameters even if a layer view currently fails resolution.
fn check_placeholders_against_params_decl(action_name: &str, params_decl: &str, placeholders: &[String]) -> Result<(), String> {
    let declared: Vec<(&str, &str)> = params_decl
        .split(',')
        .filter_map(|entry| {
            let (name, ty) = entry.trim().split_once(':')?;
            Some((name.trim(), ty.trim()))
        })
        .collect();
    for pname in placeholders {
        match declared.iter().find(|(n, _)| *n == pname.as_str()) {
            None => {
                return Err(format!(
                    "HTTP path parameter '{{{}}}' on action '{}' is not a declared parameter",
                    pname, action_name
                ));
            }
            Some((_, "bool")) => {
                return Err(format!(
                    "HTTP path parameter '{{{}}}' on action '{}' cannot have type 'bool'",
                    pname, action_name
                ));
            }
            Some(_) => {}
        }
    }
    Ok(())
}

/// Validates HTTP route bindings across a resolved view: `{param}` parameter existence and
/// non-`bool` type on the effective action, plus duplicate `(system, method, route_shape)` routes.
fn check_resolved_http_routes(spec: &crate::ast::Spec) -> Result<(), String> {
    let mut seen_routes: Vec<(Option<usize>, &str, String, &str)> = Vec::new();
    for act in &spec.actions {
        let (Some(method), Some(path)) = (&act.http_method, &act.http_path) else {
            continue;
        };
        let (norm_path, placeholders) = parse_http_path_template(path)?;
        for pname in &placeholders {
            match act.params.iter().find(|p| &p.name == pname) {
                None => {
                    return Err(format!(
                        "HTTP path parameter '{{{}}}' on action '{}' is not a declared parameter",
                        pname, act.name
                    ));
                }
                Some(p) if p.ty == crate::ast::ValueType::Bool => {
                    return Err(format!(
                        "HTTP path parameter '{{{}}}' on action '{}' cannot have type 'bool'",
                        pname, act.name
                    ));
                }
                Some(_) => {}
            }
        }
        if let Some((_, _, _, prev_act)) = seen_routes
            .iter()
            .find(|(sys, m, np, _)| *sys == act.system_idx && *m == method.as_str() && np == &norm_path)
        {
            return Err(format!(
                "duplicate HTTP route `{} \"{}\"` on action '{}' (conflicts with action '{}')",
                method, path, act.name, prev_act
            ));
        }
        seen_routes.push((act.system_idx, method.as_str(), norm_path, act.name.as_str()));
    }
    Ok(())
}

/// Checks HTTP routes in every resolving layer view affected by an edit in `layer_id`.
fn validate_http_routes_in_affected_views(db: &Db, layer_id: i64) -> Result<(), String> {
    let Some(edited_layer) = db
        .query("SELECT name FROM layers WHERE id = ?", &[BindVal::Int(layer_id)], |r| r.text(0))?
        .into_iter()
        .next()
    else {
        return Ok(());
    };
    let source = db.render_all_bspec()?;
    let Ok(parsed) = db::parse_source("db.bspec", &source) else {
        return Ok(());
    };
    let explicit_layers: Vec<&crate::ast::LayerDecl> = parsed.layers.iter().filter(|l| !l.is_implicit).collect();
    if explicit_layers.is_empty() {
        let mut view_spec = parsed;
        if crate::layers::resolve_layers("db.bspec", &mut view_spec, None).is_ok() {
            check_resolved_http_routes(&view_spec)?;
        }
        return Ok(());
    }
    let depends_on_edited = |start: &str| {
        let mut cur = Some(start);
        for _ in 0..=explicit_layers.len() {
            let Some(name) = cur else { return false };
            if name == edited_layer {
                return true;
            }
            cur = explicit_layers
                .iter()
                .find(|l| l.name == name)
                .and_then(|l| l.parent_name.as_deref());
        }
        false
    };
    for layer in &explicit_layers {
        if !depends_on_edited(&layer.name) {
            continue;
        }
        let mut view_spec = parsed.clone();
        if crate::layers::resolve_layers("db.bspec", &mut view_spec, Some(&layer.name)).is_ok() {
            check_resolved_http_routes(&view_spec)?;
        }
    }
    Ok(())
}

/// Looks up the base `action`'s `params_decl` across ancestor layers in SQLite for a
/// `refine action` row so `{param}` validation works even when `resolve_layers` fails
/// due to an unrelated semantic error elsewhere in the spec.
fn find_ancestor_base_action_params(
    db: &Db,
    layer_id: i64,
    system_name: &str,
    action_name: &str,
) -> Result<Option<String>, String> {
    let layers = db.load_layers()?;
    let mut ancestor_ids = Vec::new();
    let mut cur_parent = layers
        .iter()
        .find(|l| l.id == layer_id)
        .and_then(|l| l.parent_name.as_deref());
    for _ in 0..=layers.len() {
        let Some(pname) = cur_parent else { break };
        let Some(parent_row) = layers.iter().find(|l| l.name == pname) else { break };
        if ancestor_ids.contains(&parent_row.id) {
            break;
        }
        ancestor_ids.push(parent_row.id);
        cur_parent = parent_row.parent_name.as_deref();
    }
    if ancestor_ids.is_empty() {
        return Ok(None);
    }
    let mut candidates: Vec<(String, String)> = Vec::new();
    for aid in ancestor_ids {
        let rows = db.query(
            "SELECT system_name, name, params_decl FROM actions WHERE layer_id = ? AND is_refinement = 0 ORDER BY id",
            &[BindVal::Int(aid)],
            |r| (r.text(0), r.text(1), r.text(2)),
        )?;
        for (bsys, bname, pdecl) in rows {
            let canon = if !bname.contains('.') && !bsys.trim().is_empty() {
                format!("{}.{}", bsys.trim(), bname)
            } else {
                bname
            };
            candidates.push((canon, pdecl));
        }
    }
    if action_name.contains('.') {
        return Ok(candidates
            .into_iter()
            .find(|(canon, _)| canon == action_name)
            .map(|(_, pdecl)| pdecl));
    }
    if !system_name.trim().is_empty() {
        let qual = format!("{}.{}", system_name.trim(), action_name);
        if let Some((_, pdecl)) = candidates.iter().find(|(canon, _)| *canon == qual) {
            return Ok(Some(pdecl.clone()));
        }
    }
    if let Some((_, pdecl)) = candidates.iter().find(|(canon, _)| canon == action_name) {
        return Ok(Some(pdecl.clone()));
    }
    let suffix_matches: Vec<&str> = candidates
        .iter()
        .filter(|(canon, _)| canon.rsplit_once('.').map(|(_, s)| s) == Some(action_name))
        .map(|(_, pdecl)| pdecl.as_str())
        .collect();
    if suffix_matches.len() == 1 {
        return Ok(Some(suffix_matches[0].to_string()));
    }
    Ok(None)
}

/// Validates and updates (or clears) `http_method` and `http_path` on an `action` or `refine action` row.
fn update_action_http(db: &Db, id: i64, obj: &HashMap<String, JsonVal>) -> Result<Routed, String> {
    let Some((layer_id, is_ref, system_name, action_name, params_decl)) = db
        .query(
            "SELECT layer_id, is_refinement, system_name, name, params_decl FROM actions WHERE id = ?",
            &[BindVal::Int(id)],
            |r| (r.int(0), r.int(1) != 0, r.text(2), r.text(3), r.text(4)),
        )?
        .into_iter()
        .next()
    else {
        return Ok(no_such("action"));
    };
    let raw_method = opt_nullable_str(obj, "http_method")?
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let raw_path = opt_nullable_str(obj, "http_path")?
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let (method, path) = match (raw_method, raw_path) {
        (None, None) => (None, None),
        (Some(_), None) | (None, Some(_)) => {
            return Err("both 'http_method' and 'http_path' must be provided together, or both cleared".to_string());
        }
        (Some(m), Some(p)) => {
            let upper = m.to_ascii_uppercase();
            if !matches!(upper.as_str(), "GET" | "POST" | "PUT" | "PATCH" | "DELETE") {
                return Err(format!(
                    "http_method must be GET, POST, PUT, PATCH, or DELETE, got {:?}",
                    m
                ));
            }
            if !p.starts_with('/') || p.chars().any(|c| c == '"' || c == '\\' || c.is_control() || c.is_whitespace()) {
                return Err(format!(
                    "http_path must start with '/' and not contain quotes, backslashes, whitespace, or control characters, got {:?}",
                    p
                ));
            }
            let (_, placeholders) = parse_http_path_template(&p)?;
            if !is_ref {
                check_placeholders_against_params_decl(&action_name, &params_decl, &placeholders)?;
            } else if let Some(base_params_decl) =
                find_ancestor_base_action_params(db, layer_id, &system_name, &action_name)?
            {
                check_placeholders_against_params_decl(&action_name, &base_params_decl, &placeholders)?;
            }
            (Some(upper), Some(p))
        }
    };
    db.execute(
        "UPDATE actions SET http_method = ?, http_path = ? WHERE id = ?",
        &[BindVal::OptText(method.as_deref()), BindVal::OptText(path.as_deref()), BindVal::Int(id)],
    )?;
    // Clearing a `refine action`'s HTTP override uncovers its ancestor's route, which can
    // collide with another action in the child layer, so validate views whenever `is_ref` too.
    if method.is_some() || is_ref {
        validate_http_routes_in_affected_views(db, layer_id)?;
    }
    Ok(Routed::State)
}

/// Parses an update to a declaration's distributed lock:
/// - `"serialized": true` sets bare `serialized`, stored as `self:<decl_name>` (matching the
///   parser and `Db::render_layer_bspec`, so a system-owned action declared as `F` stores
///   `self:F` and renders `serialized` before layer resolution qualifies it to `self:Sys.F`);
/// - `"serialized": false` or `"distributed_lock": null` clears the lock;
/// - `"distributed_lock": "<key>"` stores an explicit lock key verbatim without rewriting it.
fn parse_lock_update(obj: &HashMap<String, JsonVal>, decl_name: &str) -> Result<Option<Option<String>>, String> {
    if obj.contains_key("serialized") && obj.contains_key("distributed_lock") {
        return Err("specify either 'serialized' or 'distributed_lock', not both".to_string());
    }
    if let Some(val) = obj.get("serialized") {
        return match val {
            JsonVal::Bool(true) => Ok(Some(Some(format!("self:{}", decl_name)))),
            JsonVal::Bool(false) => Ok(Some(None)),
            _ => Err("'serialized' must be a boolean".to_string()),
        };
    }
    if let Some(val) = obj.get("distributed_lock") {
        return match val {
            JsonVal::Null => Ok(Some(None)),
            JsonVal::Str(s) => {
                if s.chars().any(|c| c == '"' || c.is_control()) {
                    return Err("'distributed_lock' must not contain '\"' or control characters".to_string());
                }
                Ok(Some(Some(s.clone())))
            }
            _ => Err("'distributed_lock' must be a string or null".to_string()),
        };
    }
    Ok(None)
}

/// Updates optional metadata fields (`http_method`/`http_path`, `timeout_ms`,
/// `serialized`/`distributed_lock`, `best_effort`) on an action row via `PUT /api/actions/<id>`.
fn update_action_metadata(db: &Db, id: i64, obj: &HashMap<String, JsonVal>) -> Result<Routed, String> {
    let Some(action_name) = db
        .query("SELECT name FROM actions WHERE id = ?", &[BindVal::Int(id)], |r| r.text(0))?
        .into_iter()
        .next()
    else {
        return Ok(no_such("action"));
    };
    let mut touched = false;
    if let Some(val) = obj.get("timeout_ms") {
        let timeout_ms = match val {
            JsonVal::Null => None,
            JsonVal::Num(n) if *n >= 0 => Some(*n),
            _ => return Err("'timeout_ms' must be a non-negative integer or null".to_string()),
        };
        db.execute("UPDATE actions SET timeout_ms = ? WHERE id = ?", &[BindVal::OptInt(timeout_ms), BindVal::Int(id)])?;
        touched = true;
    }
    if let Some(lock) = parse_lock_update(obj, &action_name)? {
        db.execute(
            "UPDATE actions SET distributed_lock = ? WHERE id = ?",
            &[BindVal::OptText(lock.as_deref()), BindVal::Int(id)],
        )?;
        touched = true;
    }
    if let Some(val) = obj.get("best_effort") {
        let best_effort = match val {
            JsonVal::Bool(b) => if *b { 1 } else { 0 },
            JsonVal::Num(n) => if *n != 0 { 1 } else { 0 },
            _ => return Err("'best_effort' must be a boolean".to_string()),
        };
        db.execute("UPDATE actions SET best_effort = ? WHERE id = ?", &[BindVal::Int(best_effort), BindVal::Int(id)])?;
        touched = true;
    }
    if obj.contains_key("http_method") || obj.contains_key("http_path") {
        update_action_http(db, id, obj)?;
        touched = true;
    }
    if !touched {
        return Err("expected 'http_method'/'http_path', 'timeout_ms', 'serialized', 'distributed_lock', or 'best_effort'".to_string());
    }
    Ok(Routed::State)
}

/// Updates optional metadata fields (`serialized` / `distributed_lock`) on an event row via `PUT /api/events/<id>`.
fn update_event_metadata(db: &Db, id: i64, obj: &HashMap<String, JsonVal>) -> Result<Routed, String> {
    let Some(event_name) = db
        .query("SELECT name FROM events WHERE id = ?", &[BindVal::Int(id)], |r| r.text(0))?
        .into_iter()
        .next()
    else {
        return Ok(no_such("event"));
    };
    let Some(lock) = parse_lock_update(obj, &event_name)? else {
        return Err("expected 'serialized' or 'distributed_lock'".to_string());
    };
    db.execute(
        "UPDATE events SET distributed_lock = ? WHERE id = ?",
        &[BindVal::OptText(lock.as_deref()), BindVal::Int(id)],
    )?;
    Ok(Routed::State)
}

/// Deletes a system that owns no actions or events. Those are rendered under a `system X`
/// line, which declares the system again: deleting it from under them would "succeed" while
/// the system stayed (minus its groups). They must be deleted first.
fn delete_system(db: &Db, id: i64) -> Result<Routed, String> {
    let Some((layer_id, name)) = db
        .query("SELECT layer_id, name FROM systems WHERE id = ?", &[BindVal::Int(id)], |r| (r.int(0), r.text(1)))?
        .into_iter()
        .next()
    else {
        return Ok(Routed::NotFound("no row with that id".to_string()));
    };
    let owned = db.query(
        "SELECT (SELECT COUNT(*) FROM actions WHERE layer_id = ?1 AND TRIM(system_name) = ?2), \
                (SELECT COUNT(*) FROM events WHERE layer_id = ?1 AND TRIM(system_name) = ?2)",
        &[BindVal::Int(layer_id), BindVal::Text(&name)],
        |r| (r.int(0), r.int(1)),
    )?;
    let (actions, events) = owned.first().copied().unwrap_or((0, 0));
    if actions + events > 0 {
        return Ok(Routed::Conflict(format!(
            "system '{}' still owns {} action(s) and {} event(s) in this layer; delete them first",
            name, actions, events
        )));
    }
    db.execute("DELETE FROM systems WHERE id = ?", &[BindVal::Int(id)])?;
    Ok(changed_or_not_found(db))
}

/// Deletes an action (or `refine action`) or event row, unless references elsewhere still
/// point at it: calls, spawns, header lists, permissions, refinements or delegations, each
/// resolved in the layer that wrote it. Deleting it would leave every view that sees them
/// with semantic errors, so the client is told what to change first (409).
fn delete_member(db: &Db, kind: MemberKind, id: i64, references: Option<&SpecReferences>) -> Result<Routed, String> {
    let (table, what) = match kind {
        MemberKind::Action => ("actions", "action"),
        MemberKind::Event => ("events", "event"),
    };
    if let Some(references) = references {
        let referrers = references.referrers_of(kind, id);
        if !referrers.is_empty() {
            return Ok(Routed::Conflict(format!(
                "{} '{}' is still referenced; change or delete these first: {}",
                what,
                references.declared_name(kind, id).unwrap_or_default(),
                referrers.join("; ")
            )));
        }
    }
    db.execute(&format!("DELETE FROM {} WHERE id = ?", table), &[BindVal::Int(id)])?;
    Ok(changed_or_not_found(db))
}

/// `references`: where the spec's references point before the request (for writes).
fn route(method: &str, path: &str, body: &str, db: &Db, references: Option<&SpecReferences>) -> Result<Routed, String> {
    if method == "GET" && path == "/api/state" {
        return Ok(Routed::State);
    }
    if method == "POST" && path == "/api/reset" {
        db.reset_to_banking_example()?;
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
        let Some(id) = path_id(id_s) else { return Ok(no_such("layer")) };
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
        let Some(id) = path_id(id_s) else { return Ok(no_such("rule")) };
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
        let trimmed_map = mapped_to.trim();
        let existing_map = db
            .query(
                "SELECT id, mapped_to FROM resource_states WHERE resource_id = ? AND name = ? AND is_state = 0 ORDER BY id LIMIT 1",
                &[BindVal::Int(res_id), BindVal::Text(&name)],
                |r| (r.int(0), r.text(1)),
            )?
            .into_iter()
            .next();
        // Promote an existing standalone `is_state = 0` map row instead of inserting a duplicate map.
        if let Some((existing_id, prev_mapped)) = existing_map {
            let eff_mapped = if trimmed_map.is_empty() {
                prev_mapped.as_str()
            } else {
                trimmed_map
            };
            db.execute(
                "UPDATE resource_states SET is_state = 1, mapped_to = ? WHERE id = ?",
                &[BindVal::Text(eff_mapped), BindVal::Int(existing_id)],
            )?;
            db.execute(
                "DELETE FROM resource_states WHERE resource_id = ? AND name = ? AND is_state = 0",
                &[BindVal::Int(res_id), BindVal::Text(&name)],
            )?;
        } else {
            db.execute(
                "INSERT INTO resource_states (resource_id, name, mapped_to) VALUES (?, ?, ?)",
                &[BindVal::Int(res_id), BindVal::Text(&name), BindVal::Text(trimmed_map)],
            )?;
        }
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/resource_states/") {
        let Some(id) = path_id(id_s) else { return Ok(no_such("state")) };
        if method == "PUT" {
            let obj = parse_json_object(body)?;
            let name = req_str(&obj, "name")?;
            let mapped_to = opt_str(&obj, "mapped_to").unwrap_or_default();
            validate::identifier("name", &name)?;
            validate::optional_identifier("mapped_to", &mapped_to)?;
            let Some(is_state) = db
                .query(
                    "SELECT is_state FROM resource_states WHERE id = ?",
                    &[BindVal::Int(id)],
                    |r| r.int(0) != 0,
                )?
                .into_iter()
                .next()
            else {
                return Ok(Routed::NotFound("no row with that id".to_string()));
            };
            let trimmed_map = mapped_to.trim();
            if !is_state && trimmed_map.is_empty() {
                db.execute("DELETE FROM resource_states WHERE id = ?", &[BindVal::Int(id)])?;
                return Ok(Routed::State);
            }
            db.execute(
                "UPDATE resource_states SET name = ?, mapped_to = ?, map_order = CASE WHEN ? = '' THEN NULL ELSE map_order END WHERE id = ?",
                &[BindVal::Text(&name), BindVal::Text(trimmed_map), BindVal::Text(trimmed_map), BindVal::Int(id)],
            )?;
            return Ok(Routed::State);
        }
        if method == "DELETE" {
            let Some((res_id, st_name, is_state)) = db
                .query(
                    "SELECT resource_id, name, is_state FROM resource_states WHERE id = ?",
                    &[BindVal::Int(id)],
                    |r| (r.int(0), r.text(1), r.int(2) != 0),
                )?
                .into_iter()
                .next()
            else {
                return Ok(Routed::NotFound("no row with that id".to_string()));
            };
            db.execute("DELETE FROM resource_states WHERE id = ?", &[BindVal::Int(id)])?;
            if is_state {
                db.execute(
                    "DELETE FROM resource_states WHERE resource_id = ? AND name = ? AND is_state = 0",
                    &[BindVal::Int(res_id), BindVal::Text(&st_name)],
                )?;
            }
            return Ok(Routed::State);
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
        let Some(id) = path_id(id_s) else { return Ok(no_such("field")) };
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
        let Some(id) = path_id(id_s) else { return Ok(no_such("index")) };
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
        let Some(id) = path_id(id_s) else { return Ok(no_such("system")) };
        if method == "DELETE" {
            return delete_system(db, id);
        }
    }

    // ---- Actions: delete, metadata, faults, calls & branches ----
    if let Some(rest) = path.strip_prefix("/api/actions/") {
        if method == "DELETE" {
            // Its branches go with it (ON DELETE CASCADE).
            let Some(id) = path_id(rest) else { return Ok(no_such("action")) };
            return delete_member(db, MemberKind::Action, id, references);
        }
        if method == "PUT" && !rest.contains('/') {
            let Some(id) = path_id(rest) else { return Ok(no_such("action")) };
            let obj = parse_json_object(body)?;
            return update_action_metadata(db, id, &obj);
        }
        if let Some(id_s) = rest.strip_suffix("/http") {
            if method == "PUT" {
                let Some(id) = path_id(id_s) else { return Ok(no_such("action")) };
                let obj = parse_json_object(body)?;
                return update_action_http(db, id, &obj);
            }
        }
        if let Some(id_s) = rest.strip_suffix("/faults") {
            if method == "PUT" {
                let Some(id) = path_id(id_s) else { return Ok(no_such("action")) };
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
                let Some(id) = path_id(id_s) else { return Ok(no_such("action")) };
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
                let Some(id) = path_id(id_s) else { return Ok(no_such("action")) };
                let obj = parse_json_object(body)?;
                let return_type = opt_str(&obj, "return_type").unwrap_or_default();
                validate::return_type(&return_type)?;
                // `refine action` has no return type in the language, so it would be stored
                // but never rendered (nor checked).
                if is_refinement(db, id)? == Some(true) {
                    return Err("a `refine action` has no return type; set it on the action it refines".to_string());
                }
                db.execute(
                    "UPDATE actions SET return_type = ? WHERE id = ?",
                    &[BindVal::Text(&return_type), BindVal::Int(id)],
                )?;
                return Ok(changed_or_not_found(db));
            }
        }
        if let Some(id_s) = rest.strip_suffix("/idempotent") {
            if method == "PUT" {
                let Some(id) = path_id(id_s) else { return Ok(no_such("action")) };
                let obj = parse_json_object(body)?;
                let val = match obj.get("idempotent") {
                    Some(JsonVal::Bool(b)) => if *b { 1 } else { 0 },
                    Some(JsonVal::Num(n)) => if *n != 0 { 1 } else { 0 },
                    _ => 0,
                };
                let raw_key = opt_str(&obj, "idempotency_key").unwrap_or_default();
                validate::optional_identifier("idempotency_key", &raw_key)?;
                let ikey = if val == 0 { "" } else { raw_key.trim() };
                db.execute(
                    "UPDATE actions SET idempotent = ?, idempotency_key = ? WHERE id = ?",
                    &[BindVal::Int(val), BindVal::Text(ikey), BindVal::Int(id)],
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
        validate::qualified_name_list("spawns_csv", &spawns_csv)?;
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
                // The API's empty subcode means "none"; `on X("")` can only be imported.
                BindVal::OptText(Some(subcode.as_str()).filter(|s| !s.is_empty())),
                BindVal::Text(&spawns_csv),
                BindVal::Text(&body_txt),
            ],
        )?;
        return Ok(Routed::State);
    }
    if let Some(id_s) = path.strip_prefix("/api/action_branches/") {
        let Some(id) = path_id(id_s) else { return Ok(no_such("branch")) };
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
        if method == "DELETE" {
            // Its state handlers go with it (ON DELETE CASCADE).
            let Some(id) = path_id(rest) else { return Ok(no_such("event")) };
            return delete_member(db, MemberKind::Event, id, references);
        }
        if method == "PUT" && !rest.contains('/') {
            let Some(id) = path_id(rest) else { return Ok(no_such("event")) };
            let obj = parse_json_object(body)?;
            return update_event_metadata(db, id, &obj);
        }
        if let Some(id_s) = rest.strip_suffix("/idempotent") {
            if method == "PUT" {
                let Some(id) = path_id(id_s) else { return Ok(no_such("event")) };
                let obj = parse_json_object(body)?;
                let val = match obj.get("idempotent") {
                    Some(JsonVal::Bool(b)) => if *b { 1 } else { 0 },
                    Some(JsonVal::Num(n)) => if *n != 0 { 1 } else { 0 },
                    _ => 0,
                };
                let raw_key = opt_str(&obj, "idempotency_key").unwrap_or_default();
                validate::optional_identifier("idempotency_key", &raw_key)?;
                let ikey = if val == 0 { "" } else { raw_key.trim() };
                db.execute(
                    "UPDATE events SET idempotent = ?, idempotency_key = ? WHERE id = ?",
                    &[BindVal::Int(val), BindVal::Text(ikey), BindVal::Int(id)],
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
        validate::qualified_name_list("spawns_csv", &spawns_csv)?;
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
        let Some(id) = path_id(id_s) else { return Ok(no_such("event handler")) };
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
        let Some(id) = path_id(id_s) else { return Ok(no_such("delegation")) };
        if method == "DELETE" {
            db.execute("DELETE FROM delegations WHERE id = ?", &[BindVal::Int(id)])?;
            return Ok(changed_or_not_found(db));
        }
    }

    Ok(Routed::NotFound("not found".to_string()))
}

fn current_version(db: &Db, state_cache: &mut StateCache) -> Reply {
    match state_cache.snapshot(db) {
        Ok(snapshot) => Reply::Version(snapshot.version),
        Err(e) => Reply::Done(db_error_response("500 Internal Server Error", &e, db)),
    }
}

/// Stores a prepared optimization (see `optimization::apply`) and answers with the state
/// plus `"opt_changes"`. Runs in the task's write transaction, so the spec the optimization
/// is compared with is the one it replaces.
fn apply_optimization(prepared: &Option<Box<PreparedOptimization>>, shown_layer: Option<&str>, db: &Db, state_cache: &mut StateCache) -> Reply {
    let changes: &[OptChange] = match prepared {
        None => &[],
        Some(prepared) => {
            state_cache.forget_snapshot();
            match optimization::apply(db, prepared) {
                Ok(()) => &prepared.changes,
                Err(NotApplied::SpecChanged) => {
                    return Reply::Done(Response::error(
                        "409 Conflict",
                        "the spec changed while it was being optimized; nothing was changed, optimize again",
                    ))
                }
                Err(NotApplied::Failed(e)) => return Reply::Done(db_error_response("500 Internal Server Error", &e, db)),
            }
        }
    };
    match state_cache.state(db, shown_layer, opt_changes_json(changes)) {
        Ok(state) => Reply::State(state),
        Err(e) => Reply::Done(db_error_response("500 Internal Server Error", &e, db)),
    }
}

fn current_state_seq(db: &Db, state_cache: &mut StateCache) -> Reply {
    match state_cache.snapshot(db) {
        Ok(snapshot) => Reply::StateSeq(snapshot.seq),
        Err(e) => Reply::Done(db_error_response("500 Internal Server Error", &e, db)),
    }
}

/// Stores an import checked off the DB thread (see `import::apply`) unless its client based
/// it on a spec that has been written since, and answers with the state plus
/// `"overwritten_writes"` (writes made while it was checked, now replaced). Runs in the
/// task's write transaction, so no write can land between the base check and the store.
fn apply_import(prepared: &PreparedImport, shown_layer: Option<&str>, base: ImportBase, db: &Db, state_cache: &mut StateCache) -> Reply {
    let current_seq = match state_cache.snapshot(db) {
        Ok(snapshot) => snapshot.seq,
        Err(e) => return Reply::Done(db_error_response("500 Internal Server Error", &e, db)),
    };
    let overwritten_writes = match base {
        ImportBase::ClientSaw { state_seq, server_id } => {
            if server_id != server_instance_id() || state_seq != current_seq {
                return Reply::Done(Response::error(
                    "409 Conflict",
                    "the spec changed since you opened the import dialog; nothing was imported, reload and import again",
                ));
            }
            0
        }
        ImportBase::CheckStartedAt(seq) => current_seq.saturating_sub(seq),
    };
    state_cache.forget_snapshot();
    if let Err(e) = import::apply(db, prepared) {
        return Reply::Done(db_error_response("500 Internal Server Error", &e, db));
    }
    match state_cache.state(db, shown_layer, format!("\"overwritten_writes\":{}", overwritten_writes)) {
        Ok(state) => Reply::State(state),
        Err(e) => Reply::Done(db_error_response("500 Internal Server Error", &e, db)),
    }
}

/// `"opt_changes":[{"pass","target","description"},...]`.
fn opt_changes_json(changes: &[OptChange]) -> String {
    let items: Vec<String> = changes
        .iter()
        .map(|c| {
            format!(
                "{{\"pass\":{},\"target\":{},\"description\":{}}}",
                json_escape_str(&c.pass),
                json_escape_str(&c.target),
                json_escape_str(&c.description)
            )
        })
        .collect();
    format!("\"opt_changes\":[{}]", items.join(","))
}

/* ---- Full State Serialization ---- */

/// The spec state as last read from the DB, without verification results.
#[derive(Clone)]
struct SpecSnapshot {
    version: SourceVersion,
    /// Increases whenever the state differs from the previous snapshot's: with every write
    /// that changes something, here or by another process (`load`). Responses carry it
    /// (`"state_seq"`, with `"server_id"`) so a client can drop a response that was
    /// overtaken by a later one, e.g. a poll started before a write but answered after it.
    seq: u64,
    rendered: Arc<RenderedLayers>,
    /// Where the spec's action and event references point (for deletes and the state JSON).
    references: Arc<SpecReferences>,
    /// Each layer's JSON object without its closing brace; `"verify"` is appended last.
    open_layer_objects: Arc<Vec<String>>,
    /// The members after `"layers"` (`,"systems":[...],...`), without the closing brace.
    other_members: Arc<String>,
}

/// The DB thread's last state snapshot. Rendering a large spec's state takes seconds, so
/// reads reuse the snapshot until a request other than GET/HEAD arrives, or another process
/// (`bspec-rs load`) commits to the DB file.
#[derive(Default)]
struct StateCache {
    snapshot: Option<SpecSnapshot>,
    /// The `state_seq` of the latest snapshot.
    seq: u64,
    /// The state JSON parts the latest snapshot was taken with, to tell whether a new
    /// snapshot shows anything new (else it keeps the `state_seq`).
    latest_state: Option<(Arc<Vec<String>>, Arc<String>)>,
    /// Kept across writes so an unchanged source keeps its generation (and cached reports).
    latest_version: Option<SourceVersion>,
    /// `PRAGMA data_version` when the DB was last looked at; it changes when another
    /// connection commits.
    seen_data_version: Option<i64>,
    #[cfg(test)]
    test_hooks: TestHooks,
}

/// Code a test runs at the points of a DB task where another connection's commit used to
/// slip in unnoticed, each once.
#[cfg(test)]
#[derive(Default)]
struct TestHooks {
    /// After the task was started, before its transaction.
    before_transaction: Option<Box<dyn FnOnce()>>,
    /// After the task's transaction began and the DB was checked for external writes.
    inside_transaction: Option<Box<dyn FnOnce()>>,
}

#[cfg(test)]
impl TestHooks {
    fn run_before_transaction(&mut self) {
        if let Some(hook) = self.before_transaction.take() {
            hook();
        }
    }

    fn run_inside_transaction(&mut self) {
        if let Some(hook) = self.inside_transaction.take() {
            hook();
        }
    }
}

/// The numbering a `StateCache` gave out: what the next snapshot's `state_seq` and source
/// generation are counted from.
struct Published {
    seq: u64,
    latest_state: Option<(Arc<Vec<String>>, Arc<String>)>,
    latest_version: Option<SourceVersion>,
}

impl StateCache {
    fn forget_snapshot(&mut self) {
        self.snapshot = None;
    }

    fn published(&self) -> Published {
        Published { seq: self.seq, latest_state: self.latest_state.clone(), latest_version: self.latest_version.clone() }
    }

    /// Forgets what a task whose transaction was rolled back saw, numbering included: a
    /// snapshot of its write advanced `state_seq` (and the source generation) for a spec
    /// that was never stored, and the next read, seeing the old spec again, would advance
    /// it once more, so clients would see a change that did not happen.
    fn discard_task(&mut self, published: Published) {
        self.forget_snapshot();
        self.seq = published.seq;
        self.latest_state = published.latest_state;
        self.latest_version = published.latest_version;
    }

    /// Drops the snapshot if another process committed to the DB since it was last looked
    /// at: serving it would show a spec that is gone, check writes against it, and let an
    /// import based on it pass the `base_state_seq` check. Must run inside the task's
    /// transaction (see `run_db_task`): a commit after an earlier check went unnoticed.
    fn notice_external_writes(&mut self, db: &Db) -> Result<(), String> {
        let version = db.data_version()?;
        if self.seen_data_version.is_some_and(|seen| seen != version) {
            self.forget_snapshot();
        }
        self.seen_data_version = Some(version);
        Ok(())
    }

    /// The current snapshot, read from the DB if a write invalidated it.
    fn snapshot(&mut self, db: &Db) -> Result<SpecSnapshot, String> {
        if let Some(snapshot) = &self.snapshot {
            return Ok(snapshot.clone());
        }
        let snapshot = self.read_snapshot(db)?;
        self.snapshot = Some(snapshot.clone());
        Ok(snapshot)
    }

    /// The state for a response; `extra_members` (`"key":value,...`) are added at the top level.
    fn state(&mut self, db: &Db, requested_layer: Option<&str>, extra_members: String) -> Result<StateReply, String> {
        let snapshot = self.snapshot(db)?;
        let names = &snapshot.version.layer_names;
        let shown_layer = requested_layer
            .filter(|requested| names.iter().any(|name| name == requested))
            .map(str::to_string)
            .or_else(|| names.first().cloned());
        Ok(StateReply { snapshot, extra_members, shown_layer })
    }

    fn read_snapshot(&mut self, db: &Db) -> Result<SpecSnapshot, String> {
        let rendered = RenderedLayers::read(db)?;
        self.snapshot_of(db, rendered)
    }

    /// The snapshot of the DB whose layers render as `rendered`.
    fn snapshot_of(&mut self, db: &Db, rendered: RenderedLayers) -> Result<SpecSnapshot, String> {
        let open_layer_objects = rendered
            .layers
            .iter()
            .zip(&rendered.sources)
            .map(|(l, layer_src)| {
                format!(
                    "{{\"id\":{},\"name\":{},\"parent_name\":{},\"subsystem\":{},\"bspec\":{}",
                    l.id,
                    json_escape_str(&l.name),
                    l.parent_name.as_deref().map(json_escape_str).unwrap_or_else(|| "null".to_string()),
                    json_escape_str(&l.subsystem),
                    json_escape_str(layer_src)
                )
            })
            .collect();
        let layer_names = rendered.layers.iter().map(|l| l.name.clone()).collect();
        let references = SpecReferences::read(db, &rendered)?;
        let open_layer_objects = Arc::new(open_layer_objects);
        let other_members = Arc::new(state_members_after_layers(db, &references)?);
        Ok(SpecSnapshot {
            seq: self.seq_for(&open_layer_objects, &other_members),
            version: self.version_of(rendered.source(), layer_names),
            rendered: Arc::new(rendered),
            references: Arc::new(references),
            open_layer_objects,
            other_members,
        })
    }

    /// The `state_seq` of a snapshot with this state JSON: the latest one's if the state is
    /// the same (a write that changed nothing, e.g. a 404 delete), else the next one.
    fn seq_for(&mut self, open_layer_objects: &Arc<Vec<String>>, other_members: &Arc<String>) -> u64 {
        let unchanged = self
            .latest_state
            .as_ref()
            .is_some_and(|(layers, others)| layers == open_layer_objects && others == other_members);
        if !unchanged {
            self.seq += 1;
            self.latest_state = Some((Arc::clone(open_layer_objects), Arc::clone(other_members)));
        }
        self.seq
    }

    /// Numbers rendered sources for the verifier (see `SourceVersion`).
    fn version_of(&mut self, source: String, layer_names: Vec<String>) -> SourceVersion {
        if let Some(latest) = &self.latest_version {
            if *latest.source == *source {
                return latest.clone();
            }
        }
        let generation = self.latest_version.as_ref().map_or(1, |v| v.generation + 1);
        let version = SourceVersion { generation, source: Arc::from(source), layer_names: Arc::new(layer_names) };
        self.latest_version = Some(version.clone());
        version
    }
}

/// Distinguishes this server process from earlier ones, whose `state_seq` started over.
fn server_instance_id() -> u64 {
    static ID: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *ID.get_or_init(|| {
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos() as u64);
        // Kept below 2^53 so JavaScript reads it exactly.
        (nanos ^ ((std::process::id() as u64) << 40)) & ((1 << 53) - 1)
    })
}

/// A state response still waiting for verification results.
struct StateReply {
    snapshot: SpecSnapshot,
    extra_members: String,
    /// The layer whose verification details are included: the requested one if it exists,
    /// else the first.
    shown_layer: Option<String>,
}

impl StateReply {
    /// Adds verification: details for the shown layer (waiting up to `VERIFY_WAIT` for it)
    /// and whatever is already known about the others. Other layers carry only a summary,
    /// so a finding shared by many views is sent once rather than once per view.
    fn finish(self, verifier: &VerifyService) -> Response {
        let version = &self.snapshot.version;
        let shown_report = self
            .shown_layer
            .as_deref()
            .and_then(|layer| verifier.report_within(version, layer, VERIFY_WAIT));
        let mut body = String::from("{\"layers\":[");
        for (i, (name, object)) in version.layer_names.iter().zip(self.snapshot.open_layer_objects.iter()).enumerate() {
            if i > 0 {
                body.push(',');
            }
            body.push_str(object);
            body.push_str(",\"verify\":");
            if self.shown_layer.as_deref() == Some(name.as_str()) {
                body.push_str(&verify_json(shown_report.as_deref(), true));
            } else {
                body.push_str(&verify_json(verifier.cached_report(version, name).as_deref(), false));
            }
            body.push('}');
        }
        body.push(']');
        body.push_str(&self.snapshot.other_members);
        body.push_str(&format!(",\"server_id\":{},\"state_seq\":{}", server_instance_id(), self.snapshot.seq));
        if !self.extra_members.is_empty() {
            body.push(',');
            body.push_str(&self.extra_members);
        }
        body.push('}');
        Response { status: "200 OK", content_type: "application/json", body }
    }
}

/// A layer's `"verify"` member. `status` is `verified`, `errors` (the view does not parse,
/// resolve or pass sema), `budget_exceeded` (findings so far only) or `pending` (not
/// verified yet; ask again). With `details`, errors and up to `MAX_FINDINGS_PER_RESPONSE`
/// findings are listed; `finding_count` is the number of distinct findings.
fn verify_json(report: Option<&LayerReport>, details: bool) -> String {
    let Some(report) = report else {
        return "{\"status\":\"pending\",\"ok\":null,\"elapsed_ms\":null,\"errors\":[],\"findings\":[],\"finding_count\":null,\"details\":false}".to_string();
    };
    let (errors, findings): (&[String], &[VerifyFinding]) = if details {
        (&report.errors, &report.findings[..report.findings.len().min(MAX_FINDINGS_PER_RESPONSE)])
    } else {
        (&[], &[])
    };
    let errors_json: Vec<String> = errors.iter().map(|e| json_escape_str(e)).collect();
    let findings_json: Vec<String> = findings.iter().map(finding_json).collect();
    format!(
        "{{\"status\":\"{}\",\"ok\":{},\"elapsed_ms\":{:.2},\"errors\":[{}],\"findings\":[{}],\"finding_count\":{},\"details\":{}}}",
        report.status.as_str(),
        report.ok(),
        report.elapsed_ms,
        errors_json.join(","),
        findings_json.join(","),
        report.finding_count,
        details
    )
}

fn finding_json(f: &VerifyFinding) -> String {
    format!(
        "{{\"kind\":{},\"subject\":{},\"branch\":{},\"rule\":{},\"message\":{},\"counterexample\":{}}}",
        json_escape_str(&f.kind),
        json_escape_str(&f.subject),
        f.branch.as_deref().map(json_escape_str).unwrap_or_else(|| "null".to_string()),
        f.rule.as_deref().map(json_escape_str).unwrap_or_else(|| "null".to_string()),
        json_escape_str(&f.message),
        f.counterexample_json.as_deref().unwrap_or("null"),
    )
}

/// `,"systems":[...],...,"delegations":[...]`: every table of the state except layers.
fn state_members_after_layers(db: &Db, references: &SpecReferences) -> Result<String, String> {
    let mut out = String::new();
    // Systems
    out.push_str(",\"systems\":[");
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
            "SELECT id, name, mapped_to, is_state FROM resource_states WHERE resource_id = ? AND (is_state != 0 OR TRIM(mapped_to) != '') ORDER BY id",
            &[BindVal::Int(*id)],
            |r| (r.int(0), r.text(1), r.text(2), r.int(3) != 0),
        )?;
        for (si, (sid, sn, sm, is_st)) in states.iter().enumerate() {
            if si > 0 { out.push(','); }
            out.push_str(&format!(
                "{{\"id\":{},\"name\":{},\"mapped_to\":{},\"is_state\":{}}}",
                sid, json_escape_str(sn), json_escape_str(sm), is_st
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
            "{{\"id\":{},\"layer_id\":{},\"name\":{},\"action_name\":{},{},\"params_csv\":{},\"body\":{}}}",
            id, lid, json_escape_str(name), json_escape_str(act), references.permission_json(*id), json_escape_str(params), json_escape_str(body)
        ));
    }

    // Actions (with branches nested)
    out.push_str("],\"actions\":[");
    let actions = db.query(
        "SELECT id, layer_id, system_name, name, is_refinement, idempotent, idempotency_key, distributed_lock, timeout_ms, best_effort, http_method, http_path, params_decl, return_type, faults_csv, calls_csv FROM actions ORDER BY id",
        &[],
        |r| {
            (
                r.int(0),
                r.int(1),
                r.text(2),
                r.text(3),
                r.int(4) != 0,
                r.int(5) != 0,
                r.text(6),
                r.opt_text(7),
                r.opt_int(8),
                r.int(9) != 0,
                r.opt_text(10),
                r.opt_text(11),
                r.text(12),
                r.text(13),
                r.text(14),
                r.text(15),
            )
        },
    )?;
    let branches_of = db.query_grouped(
        "SELECT action_id, id, category, subcode, spawns_csv, body_txt FROM action_branches ORDER BY sort_order, id",
        &[],
        |r| (r.int(1), r.text(2), r.opt_text(3), r.text(4), r.text(5)),
    )?;
    for (i, (id, lid, sys_name, name, is_ref, is_idem, idem_key, dlock, timeout_ms, best_effort, http_method, http_path, params, ret_ty, faults_csv, calls_csv)) in actions.iter().enumerate() {
        if i > 0 { out.push(','); }
        let json_opt_str = |v: &Option<String>| v.as_deref().map(json_escape_str).unwrap_or_else(|| "null".to_string());
        let timeout_json = timeout_ms.map(|ms| ms.to_string()).unwrap_or_else(|| "null".to_string());
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"system_name\":{},\"name\":{},\"is_refinement\":{},\"idempotent\":{},\"idempotency_key\":{},\"distributed_lock\":{},\"timeout_ms\":{},\"best_effort\":{},\"http_method\":{},\"http_path\":{},\"params_decl\":{},\"return_type\":{},\"faults_csv\":{},\"calls_csv\":{},{},\"branches\":[",
            id,
            lid,
            json_escape_str(sys_name),
            json_escape_str(name),
            is_ref,
            is_idem,
            json_escape_str(idem_key),
            json_opt_str(dlock),
            timeout_json,
            best_effort,
            json_opt_str(http_method),
            json_opt_str(http_path),
            json_escape_str(params),
            json_escape_str(ret_ty),
            json_escape_str(faults_csv),
            json_escape_str(calls_csv),
            references.declaration_json(MemberKind::Action, *id)
        ));
        let branches = branches_of.get(id).map_or(&[][..], Vec::as_slice);
        for (bi, (bid, cat, sub, sp, body_txt)) in branches.iter().enumerate() {
            if bi > 0 { out.push(','); }
            out.push_str(&format!(
                "{{\"id\":{},\"category\":{},\"subcode\":{},\"spawns_csv\":{},\"body_txt\":{},{}}}",
                bid, json_escape_str(cat), sub.as_deref().map(json_escape_str).unwrap_or_else(|| "null".to_string()), json_escape_str(sp), json_escape_str(body_txt),
                references.outcome_json(MemberKind::Action, *id, bi)
            ));
        }
        out.push_str("]}");
    }

    // Events (with state handlers nested)
    out.push_str("],\"events\":[");
    let events = db.query(
        "SELECT id, layer_id, system_name, name, idempotent, idempotency_key, distributed_lock, params_decl, calls_csv FROM events ORDER BY id",
        &[],
        |r| (r.int(0), r.int(1), r.text(2), r.text(3), r.int(4) != 0, r.text(5), r.opt_text(6), r.text(7), r.text(8)),
    )?;
    let handlers_of = db.query_grouped(
        "SELECT event_id, id, state_name, calls_csv, spawns_csv, body_txt FROM event_handlers ORDER BY sort_order, id",
        &[],
        |r| (r.int(1), r.text(2), r.text(3), r.text(4), r.text(5)),
    )?;
    for (i, (id, lid, sys_name, name, is_idem, idem_key, dlock, params, calls_csv)) in events.iter().enumerate() {
        if i > 0 { out.push(','); }
        let dlock_json = dlock.as_deref().map(json_escape_str).unwrap_or_else(|| "null".to_string());
        out.push_str(&format!(
            "{{\"id\":{},\"layer_id\":{},\"system_name\":{},\"name\":{},\"idempotent\":{},\"idempotency_key\":{},\"distributed_lock\":{},\"params_decl\":{},\"calls_csv\":{},{},\"handlers\":[",
            id,
            lid,
            json_escape_str(sys_name),
            json_escape_str(name),
            is_idem,
            json_escape_str(idem_key),
            dlock_json,
            json_escape_str(params),
            json_escape_str(calls_csv),
            references.declaration_json(MemberKind::Event, *id)
        ));
        let handlers = handlers_of.get(id).map_or(&[][..], Vec::as_slice);
        for (hi, (hid, st, cl, sp, body_txt)) in handlers.iter().enumerate() {
            if hi > 0 { out.push(','); }
            out.push_str(&format!(
                "{{\"id\":{},\"state_name\":{},\"calls_csv\":{},\"spawns_csv\":{},\"body_txt\":{},{}}}",
                hid, json_escape_str(st), json_escape_str(cl), json_escape_str(sp), json_escape_str(body_txt),
                references.outcome_json(MemberKind::Event, *id, hi)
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

    out.push(']');
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request() -> Request {
        Request {
            method: "POST".to_string(),
            path: "/api/rules".to_string(),
            shown_layer: None,
            headers: Vec::new(),
            body: String::new(),
        }
    }

    fn status_of(reply: Reply) -> &'static str {
        match reply {
            Reply::Done(response) => response.status,
            Reply::State(_) => "state",
            Reply::Version(_) => "version",
            Reply::StateSeq(_) => "state_seq",
        }
    }

    const SHORT: Duration = Duration::from_millis(200);

    /// A connection slot is given back when its holder is dropped, which also happens when
    /// a connection thread unwinds from a panic (not exercised here: dev builds use the
    /// Cranelift backend, where a panic aborts instead of unwinding).
    #[test]
    fn a_connection_slot_is_given_back_when_dropped() {
        let open_connections = Arc::new(AtomicUsize::new(0));
        let slots: Vec<ConnectionSlot> = (0..3).map(|_| ConnectionSlot::take(&open_connections)).collect();
        assert_eq!(open_connections.load(Ordering::SeqCst), 3);
        let holder = thread::spawn(move || drop(slots));
        holder.join().unwrap();
        assert_eq!(open_connections.load(Ordering::SeqCst), 0);
    }

    /// A request still queued when its client gives up is withdrawn: it gets 503 and the
    /// DB thread can no longer start it.
    #[test]
    fn a_withdrawn_request_never_runs() {
        let (jobs, queue) = mpsc::channel::<DbJob>();
        let status = status_of(run_on_db_thread(DbTask::Http(request()), &jobs, SHORT, SHORT));
        assert_eq!(status, "503 Service Unavailable");
        let job = queue.recv().unwrap();
        assert!(job.lifecycle.compare_exchange(QUEUED, STARTED, Ordering::SeqCst, Ordering::SeqCst).is_err());
    }

    /// A started request that outlives every wait is reported as 504 "result unknown",
    /// never as the retryable 503, because it may still commit.
    #[test]
    fn a_started_request_is_never_answered_with_try_again() {
        let (jobs, queue) = mpsc::channel::<DbJob>();
        let db_thread = thread::spawn(move || {
            let job = queue.recv().unwrap();
            assert!(job.lifecycle.compare_exchange(QUEUED, STARTED, Ordering::SeqCst, Ordering::SeqCst).is_ok());
            thread::sleep(SHORT * 4);
            let _ = job.reply.send(Reply::Done(Response::error("200 OK", "committed")));
        });
        let reply = run_on_db_thread(DbTask::Http(request()), &jobs, SHORT, SHORT);
        assert_eq!(status_of(reply), "504 Gateway Timeout");
        db_thread.join().unwrap();

        // Started but finished within the running wait: the client gets the real result.
        let (jobs, queue) = mpsc::channel::<DbJob>();
        let db_thread = thread::spawn(move || {
            let job = queue.recv().unwrap();
            job.lifecycle.store(STARTED, Ordering::SeqCst);
            thread::sleep(SHORT * 2);
            let _ = job.reply.send(Reply::Done(Response::error("200 OK", "committed")));
        });
        let reply = run_on_db_thread(DbTask::Http(request()), &jobs, SHORT, Duration::from_secs(10));
        assert_eq!(status_of(reply), "200 OK");
        db_thread.join().unwrap();
    }

    #[cfg(target_os = "linux")]
    extern "C" {
        fn setsockopt(socket: i32, level: i32, name: i32, value: *const std::ffi::c_void, len: u32) -> i32;
    }

    /// Shrinks a socket buffer so a test can fill it quickly (Linux constants).
    #[cfg(target_os = "linux")]
    fn set_buffer_size(stream: &TcpStream, option: i32, bytes: i32) {
        use std::os::fd::AsRawFd;
        const SOL_SOCKET: i32 = 1;
        let value = bytes;
        let rc = unsafe { setsockopt(stream.as_raw_fd(), SOL_SOCKET, option, &value as *const i32 as *const _, 4) };
        assert_eq!(rc, 0);
    }

    /// A client that never reads cannot hold the connection past the response deadline.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_client_that_does_not_read_is_cut_off_at_the_deadline() {
        const SO_SNDBUF: i32 = 7;
        const SO_RCVBUF: i32 = 8;
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        set_buffer_size(&client, SO_RCVBUF, 4096);
        let (mut server_side, _) = listener.accept().unwrap();
        set_buffer_size(&server_side, SO_SNDBUF, 4096);
        let response = Response { status: "200 OK", content_type: "application/json", body: "x".repeat(8 * 1024 * 1024) };
        let started = Instant::now();
        write_response_by(&mut server_side, &response, true, started + Duration::from_millis(500));
        let elapsed = started.elapsed();
        assert!(elapsed >= Duration::from_millis(500) && elapsed < Duration::from_secs(5), "{:?}", elapsed);
        drop(client);
    }

    #[test]
    fn query_parameters_are_decoded() {
        assert_eq!(query_param("a=1&layer=eng%5Fx", "layer").as_deref(), Some("eng_x"));
        assert_eq!(query_param("layer=a+b%zz", "layer").as_deref(), Some("a b%zz"));
        assert_eq!(query_param("other=1", "layer"), None);
    }

    /// A spec stored by an older version may fail checks added since (e.g. new sema rules);
    /// the studio must still serve it and show the errors.
    #[test]
    fn stored_specs_that_no_longer_check_are_shown_with_their_errors() {
        let db = Db::open(":memory:").unwrap();
        db.exec(
            "INSERT INTO layers (id, name) VALUES (1, 'old');
             INSERT INTO rules (layer_id, name, body) VALUES (1, 'R', 'forall x: Missing => true');",
        )
        .unwrap();
        let mut cache = StateCache::default();
        let state = cache.state(&db, None, String::new()).unwrap();
        let body = state.finish(&VerifyService::start()).body;
        assert!(body.contains("\"status\":\"errors\",\"ok\":false"), "{}", body);
        assert!(body.contains("Missing"), "{}", body);
    }

    /// An import is stored over writes made while it was checked only when its client did
    /// not base it on a spec version, and then the response counts them; one based on an
    /// older version is refused (409) and changes nothing.
    #[test]
    fn an_import_never_silently_overwrites_writes_made_while_it_was_checked() {
        let db = Db::open(":memory:").unwrap();
        db.exec("INSERT INTO layers (id, name) VALUES (1, 'base');").unwrap();
        let mut cache = StateCache::default();
        let seq_at_check_start = cache.snapshot(&db).unwrap().seq;
        // Prepared by hand: `import::prepare` checks one import at a time, and its own tests
        // hold that slot.
        let spec = db::parse_source("t.bspec", "layer base\nresource R { states { A } initial A }\n").unwrap();
        let scratch = Db::open(":memory:").unwrap();
        scratch.store_exactly(&spec).unwrap();
        let prepared = PreparedImport { spec, stored_source: scratch.render_all_bspec().unwrap() };

        // A write acknowledged while the import was being checked.
        let mut edit = request();
        edit.body = "{\"layer_id\":1,\"name\":\"Concurrent\",\"body\":\"true\"}".to_string();
        assert_eq!(status_of(execute_request(&edit, &db, &mut cache)), "state");
        let has_edit = |db: &Db| db.render_all_bspec().unwrap().contains("Concurrent");

        let stale = ImportBase::ClientSaw { state_seq: seq_at_check_start, server_id: server_instance_id() };
        assert_eq!(status_of(apply_import(&prepared, None, stale, &db, &mut cache)), "409 Conflict");
        assert!(has_edit(&db), "a refused import changed the spec");
        let other_server = ImportBase::ClientSaw { state_seq: cache.snapshot(&db).unwrap().seq, server_id: server_instance_id() ^ 1 };
        assert_eq!(status_of(apply_import(&prepared, None, other_server, &db, &mut cache)), "409 Conflict");

        let Reply::State(state) = apply_import(&prepared, None, ImportBase::CheckStartedAt(seq_at_check_start), &db, &mut cache) else {
            panic!("import without a base was not stored");
        };
        assert_eq!(state.extra_members, "\"overwritten_writes\":1");
        assert!(!has_edit(&db));

        let current = ImportBase::ClientSaw { state_seq: cache.snapshot(&db).unwrap().seq, server_id: server_instance_id() };
        assert_eq!(status_of(apply_import(&prepared, None, current, &db, &mut cache)), "state");
    }

    /// A DB file (two connections cannot share an in-memory DB), removed when dropped.
    struct TempDb {
        path: String,
    }

    impl TempDb {
        fn new(tag: &str) -> Self {
            let path = std::env::temp_dir().join(format!("bspec-web-unit-{}-{}.db", std::process::id(), tag));
            let _ = std::fs::remove_file(&path);
            TempDb { path: path.to_str().unwrap().to_string() }
        }

        /// A connection like the studio's, holding `source`.
        fn open_with(&self, source: &str) -> Db {
            let db = Db::open(&self.path).unwrap();
            db.store_exactly(&db::parse_source("t.bspec", source).unwrap()).unwrap();
            db
        }

        /// Another process's connection that gives up at once on a lock instead of waiting.
        fn other_process(&self) -> Db {
            let db = Db::open(&self.path).unwrap();
            db.exec("PRAGMA busy_timeout = 0;").unwrap();
            db
        }
    }

    impl Drop for TempDb {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.path);
            let _ = std::fs::remove_file(format!("{}-journal", self.path));
        }
    }

    fn http(method: &str, path: &str, body: &str) -> DbTask {
        DbTask::Http(Request { method: method.to_string(), path: path.to_string(), body: body.to_string(), ..request() })
    }

    const TWO_ACTIONS: &str = "layer base\nresource R { states { A } initial A }\nsystem Pay\n\
                               action F(r: R) { on Ok }\naction G(r: R) { on Ok }\n";

    /// Another process makes `G` call `F` after a delete of `F` was started but before it
    /// took the write lock. The delete must see that call and refuse (409): it used to check
    /// for external writes first and then write over a spec it had not seen, leaving `calls F`
    /// dangling.
    #[test]
    fn a_write_never_applies_over_an_external_commit_it_did_not_see() {
        let file = TempDb::new("unseen-commit");
        let db = file.open_with(TWO_ACTIONS);
        // Opened first: opening a connection may write to the DB (schema upgrades).
        let other = file.other_process();
        let mut cache = StateCache::default();
        assert_eq!(status_of(run_db_task(http("GET", "/api/state", ""), &db, &mut cache)), "state");
        assert!(cache.snapshot.is_some(), "the delete below must start from a cached snapshot");

        let f = db.query("SELECT id FROM actions WHERE name = 'F'", &[], |r| r.int(0)).unwrap()[0];
        cache.test_hooks.before_transaction = Some(Box::new(move || {
            other.execute("UPDATE actions SET calls_csv = 'F' WHERE name = 'G'", &[]).unwrap();
        }));
        let reply = run_db_task(http("DELETE", &format!("/api/actions/{}", f), ""), &db, &mut cache);
        assert_eq!(status_of(reply), "409 Conflict");
        assert!(db.render_all_bspec().unwrap().contains("action F("), "F was deleted while G calls it");
    }

    /// While a task runs, from the check for external writes until it ends, no other process
    /// can commit: neither during a write (whose checks would be stale) nor during a read
    /// (whose response would mix two DB versions).
    #[test]
    fn other_processes_cannot_commit_while_a_task_runs() {
        let file = TempDb::new("no-commit-inside");
        let db = file.open_with(TWO_ACTIONS);
        let mut cache = StateCache::default();
        let tasks = [
            ("GET", "/api/state", String::new()),
            ("POST", "/api/rules", "{\"layer_id\":1,\"name\":\"Mine\",\"body\":\"true\"}".to_string()),
        ];
        for (method, path, body) in tasks {
            let other = file.other_process();
            let attempt = std::rc::Rc::new(std::cell::RefCell::new(None));
            let record = std::rc::Rc::clone(&attempt);
            cache.test_hooks.inside_transaction = Some(Box::new(move || {
                let outcome = other.execute("UPDATE actions SET calls_csv = 'F' WHERE name = 'G'", &[]);
                *record.borrow_mut() = Some((outcome, other.take_contention()));
            }));
            assert_eq!(status_of(run_db_task(http(method, path, &body), &db, &mut cache)), "state", "{} {}", method, path);
            let (outcome, contended) = attempt.borrow_mut().take().expect("hook ran");
            assert!(outcome.is_err() && contended, "{} {}: {:?}", method, path, outcome);
        }
        assert!(!db.render_all_bspec().unwrap().contains("calls F"));
        file.other_process().execute("UPDATE actions SET calls_csv = 'F' WHERE name = 'G'", &[]).expect("unlocked after the tasks");
    }

    /// A write that cannot get the DB's lock because another process holds it is answered
    /// 503 ("not applied, retry"), not 400 as if the request were wrong; reads still work.
    #[test]
    fn writes_blocked_by_another_process_are_answered_not_applied() {
        let file = TempDb::new("blocked-write");
        let db = file.open_with(TWO_ACTIONS);
        db.exec("PRAGMA busy_timeout = 50;").unwrap();
        let mut cache = StateCache::default();
        let other = file.other_process();
        other.begin_write().unwrap();

        let rule = "{\"layer_id\":1,\"name\":\"Mine\",\"body\":\"true\"}";
        assert_eq!(status_of(run_db_task(http("POST", "/api/rules", rule), &db, &mut cache)), "503 Service Unavailable");
        let spec = db::parse_source("t.bspec", "layer base\n").unwrap();
        let scratch = Db::open(":memory:").unwrap();
        scratch.store_exactly(&spec).unwrap();
        let prepared = Box::new(PreparedImport { spec, stored_source: scratch.render_all_bspec().unwrap() });
        let import = DbTask::ApplyImport { prepared, shown_layer: None, base: ImportBase::CheckStartedAt(0) };
        assert_eq!(status_of(run_db_task(import, &db, &mut cache)), "503 Service Unavailable");
        assert_eq!(status_of(run_db_task(http("GET", "/api/state", ""), &db, &mut cache)), "state");

        other.rollback();
        assert_eq!(status_of(run_db_task(http("POST", "/api/rules", rule), &db, &mut cache)), "state");
    }

    /// A request whose text looks like the old contention marker is still a bad request:
    /// contention used to be read from the error message, which quotes the request.
    #[test]
    fn request_text_cannot_make_an_error_look_like_lock_contention() {
        let file = TempDb::new("forged-contention");
        let db = file.open_with(TWO_ACTIONS);
        let mut cache = StateCache::default();
        let rule = "{\"layer_id\":1,\"name\":\"x [lock contention]\",\"body\":\"no_such_name > 0\"}";
        let reply = run_db_task(http("POST", "/api/rules", rule), &db, &mut cache);
        assert_eq!(status_of(reply), "400 Bad Request");
    }

    fn state_seq_of(reply: Reply) -> u64 {
        match reply {
            Reply::State(state) => state.snapshot.seq,
            other => panic!("expected a state, got {}", status_of(other)),
        }
    }

    /// A write whose COMMIT fails (another process is still reading) changed nothing, so the
    /// `state_seq` must not move: it used to keep the step the write's snapshot took, and the
    /// next read stepped again, so clients saw two changes where there was none.
    #[test]
    fn a_failed_commit_leaves_the_state_sequence_alone() {
        let file = TempDb::new("failed-commit");
        let db = file.open_with(TWO_ACTIONS);
        db.exec("PRAGMA busy_timeout = 50;").unwrap();
        let mut cache = StateCache::default();
        let seq = state_seq_of(run_db_task(http("GET", "/api/state", ""), &db, &mut cache));

        // A reader's shared lock lets the write begin but not commit.
        let other = file.other_process();
        other.begin_read().unwrap();
        other.layer_count().unwrap();
        let rule = "{\"layer_id\":1,\"name\":\"Mine\",\"body\":\"true\"}";
        assert_eq!(status_of(run_db_task(http("POST", "/api/rules", rule), &db, &mut cache)), "503 Service Unavailable");
        other.rollback();

        assert_eq!(state_seq_of(run_db_task(http("GET", "/api/state", ""), &db, &mut cache)), seq);
        assert!(!db.render_all_bspec().unwrap().contains("Mine"), "the write was not committed");
        // The next real change is the next step.
        assert_eq!(state_seq_of(run_db_task(http("POST", "/api/rules", rule), &db, &mut cache)), seq + 1);
    }

    #[test]
    fn import_bases_are_read_from_the_request() {
        assert_eq!(import_request("{\"bspec\":\"x\"}").unwrap(), ("x".to_string(), None));
        assert_eq!(
            import_request("{\"bspec\":\"x\",\"base_state_seq\":7,\"base_server_id\":9}").unwrap().1,
            Some(ImportBase::ClientSaw { state_seq: 7, server_id: 9 })
        );
        assert!(import_request("{\"bspec\":\"x\",\"base_state_seq\":\"7\",\"base_server_id\":9}").is_err());
    }

    #[test]
    fn refine_action_http_validates_ancestor_params_even_when_layers_fail_and_resource_states_promote_cleanly() {
        let src = "layer base\n\
                   resource R { states { Open, Closed } initial Open }\n\
                   system Pay\n\
                   action Send(r: R, req_id: key, flag: bool) { on Ok }\n\
                   layer leaf refines base\n\
                   refine resource R { states { Hold } map Hold -> Open }\n\
                   refine action Pay.Send { on Ok }\n";
        let file = TempDb::new("unresolved-refine-http");
        let db = file.open_with(src);

        // Break `resolve_layers` by inserting a dangling `refine action Ghost` in `leaf`,
        // then verify `update_action_http` STILL rejects `{unknown_param}` and `{flag}` (`bool`)
        // on `refine action Pay.Send` via SQLite ancestor `params_decl` lookup!
        let leaf_lid = db.query("SELECT id FROM layers WHERE name = 'leaf'", &[], |r| r.int(0)).unwrap()[0];
        db.execute(
            "INSERT INTO actions (layer_id, system_name, name, is_refinement) VALUES (?, '', 'Ghost', 1)",
            &[BindVal::Int(leaf_lid)],
        )
        .unwrap();
        let refine_id = db
            .query("SELECT id FROM actions WHERE name = 'Pay.Send' AND is_refinement = 1", &[], |r| r.int(0))
            .unwrap()[0];

        let mut cache = StateCache::default();
        for bad_path in ["/v1/{unknown_param}", "/v1/{flag}"] {
            let body = format!("{{\"http_method\":\"POST\",\"http_path\":\"{}\"}}", bad_path);
            let reply = run_db_task(http("PUT", &format!("/api/actions/{}/http", refine_id), &body), &db, &mut cache);
            assert_eq!(status_of(reply), "400 Bad Request", "accepted {} despite unresolved layer", bad_path);
        }

        // Remove the broken row, then test `is_state = 0` promotion on POST and orphan cleanup on DELETE.
        db.execute("DELETE FROM actions WHERE name = 'Ghost'", &[]).unwrap();
        let leaf_res_id = db
            .query("SELECT id FROM resources WHERE layer_id = ? AND name = 'R'", &[BindVal::Int(leaf_lid)], |r| r.int(0))
            .unwrap()[0];
        // Seed an `is_state = 0` row (`Frozen -> Closed`) and promote it via `POST /api/resource_states` with empty `mapped_to`.
        db.execute(
            "INSERT INTO resource_states (resource_id, name, mapped_to, is_state) VALUES (?, 'Frozen', 'Closed', 0)",
            &[BindVal::Int(leaf_res_id)],
        )
        .unwrap();
        let mut cache2 = StateCache::default();
        let post_body = format!("{{\"resource_id\":{},\"name\":\"Frozen\",\"mapped_to\":\"\"}}", leaf_res_id);
        assert_eq!(
            status_of(run_db_task(http("POST", "/api/resource_states", &post_body), &db, &mut cache2)),
            "state"
        );
        let frozen_rows = db
            .query(
                "SELECT id, is_state, mapped_to FROM resource_states WHERE resource_id = ? AND name = 'Frozen'",
                &[BindVal::Int(leaf_res_id)],
                |r| (r.int(0), r.int(1), r.text(2)),
            )
            .unwrap();
        assert_eq!(frozen_rows.len(), 1, "POST must promote existing is_state=0 row instead of duplicating");
        assert_eq!((frozen_rows[0].1, frozen_rows[0].2.as_str()), (1, "Closed"));

        // Seed an extra `is_state = 0` row alongside the `is_state = 1` `Frozen` row and verify DELETE removes both!
        db.execute(
            "INSERT INTO resource_states (resource_id, name, mapped_to, is_state) VALUES (?, 'Frozen', 'Open', 0)",
            &[BindVal::Int(leaf_res_id)],
        )
        .unwrap();
        assert_eq!(
            status_of(run_db_task(
                http("DELETE", &format!("/api/resource_states/{}", frozen_rows[0].0), ""),
                &db,
                &mut cache2
            )),
            "state"
        );
        let rem = db
            .query(
                "SELECT COUNT(*) FROM resource_states WHERE resource_id = ? AND name = 'Frozen'",
                &[BindVal::Int(leaf_res_id)],
                |r| r.int(0),
            )
            .unwrap()[0];
        assert_eq!(rem, 0, "DELETE on is_state=1 row must also remove orphan is_state=0 rows");
    }
}
