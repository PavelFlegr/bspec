//! End-to-end tests of the `serve` HTTP API: robustness, origin checks, and encoding.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::PathBuf;
use std::process::{Child, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

/// A `serve` process on an ephemeral port with its own temp DB; killed and cleaned up on drop,
/// including when the test panics.
struct Server {
    child: Child,
    port: u16,
    db_path: PathBuf,
    _stdout: BufReader<ChildStdout>,
}

impl Server {
    fn start() -> Server {
        static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
        let db_path = std::env::temp_dir().join(format!(
            "bspec-web-api-{}-{}.db",
            std::process::id(),
            NEXT_ID.fetch_add(1, Ordering::SeqCst)
        ));
        let _ = std::fs::remove_file(&db_path);
        let mut command = Command::new(env!("CARGO_BIN_EXE_bspec-rs"));
        command.args(["serve", "--port", "0", "--db"]).arg(&db_path).stdout(Stdio::piped());
        kill_when_test_thread_exits(&mut command);
        let mut child = command
            .spawn()
            .expect("start bspec-rs serve");
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let mut banner = String::new();
        stdout.read_line(&mut banner).expect("read server banner");
        let port = banner
            .split("http://127.0.0.1:")
            .nth(1)
            .and_then(|rest| rest.split_whitespace().next())
            .and_then(|p| p.parse().ok())
            .unwrap_or_else(|| panic!("no port in banner {:?}", banner));
        Server { child, port, db_path, _stdout: stdout }
    }

    fn host(&self) -> String {
        format!("127.0.0.1:{}", self.port)
    }

    /// Sends raw request bytes and returns (status code, response body).
    fn send_raw(&self, request: &[u8]) -> (u16, String) {
        let mut stream = TcpStream::connect(("127.0.0.1", self.port)).expect("connect");
        stream.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
        stream.write_all(request).expect("write request");
        let mut response = Vec::new();
        stream.read_to_end(&mut response).expect("read response");
        let text = String::from_utf8(response).expect("response is UTF-8");
        let status = text
            .split_whitespace()
            .nth(1)
            .and_then(|s| s.parse().ok())
            .unwrap_or_else(|| panic!("bad response {:?}", text));
        let body = text.split_once("\r\n\r\n").map(|(_, b)| b.to_string()).unwrap_or_default();
        (status, body)
    }

    /// Sends raw request bytes and returns the whole response, headers included.
    fn send_raw_full(&self, request: &[u8]) -> String {
        let mut stream = TcpStream::connect(("127.0.0.1", self.port)).expect("connect");
        stream.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
        stream.write_all(request).expect("write request");
        let mut response = Vec::new();
        stream.read_to_end(&mut response).expect("read response");
        String::from_utf8(response).expect("response is UTF-8")
    }

    fn get_state(&self) -> (u16, String) {
        self.send_raw(format!("GET /api/state HTTP/1.1\r\nHost: {}\r\n\r\n", self.host()).as_bytes())
    }

    fn send_json(&self, method: &str, path: &str, json: &str) -> (u16, String) {
        let request = format!(
            "{} {} HTTP/1.1\r\nHost: {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
            method,
            path,
            self.host(),
            json.len(),
            json
        );
        self.send_raw(request.as_bytes())
    }

    fn first_layer_id(&self) -> i64 {
        let (_, state) = self.get_state();
        let rest = state.split("{\"layers\":[{\"id\":").nth(1).expect("state has a layer");
        rest.split(',').next().unwrap().parse().unwrap()
    }
}

/// `Drop` alone is not enough: dev builds use the Cranelift backend, where a panic aborts
/// the test process without unwinding, so a failing test would leave its server running.
/// The kernel kills the server when the thread that spawned it exits, however it exits.
#[cfg(target_os = "linux")]
fn kill_when_test_thread_exits(command: &mut Command) {
    use std::os::unix::process::CommandExt;
    extern "C" {
        fn prctl(option: i32, arg2: u64, arg3: u64, arg4: u64, arg5: u64) -> i32;
    }
    const PR_SET_PDEATHSIG: i32 = 1;
    const SIGKILL: u64 = 9;
    // SAFETY: prctl is async-signal-safe and touches no memory of the parent.
    unsafe {
        command.pre_exec(|| {
            prctl(PR_SET_PDEATHSIG, SIGKILL, 0, 0, 0);
            Ok(())
        });
    }
}

#[cfg(not(target_os = "linux"))]
fn kill_when_test_thread_exits(_command: &mut Command) {}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = std::fs::remove_file(&self.db_path);
        let _ = std::fs::remove_file(self.db_path.with_extension("db-journal"));
    }
}

#[test]
fn huge_content_length_is_rejected_without_killing_server() {
    let server = Server::start();
    let request = format!(
        "POST /api/import HTTP/1.1\r\nHost: {}\r\nContent-Type: application/json\r\nContent-Length: 18446744073709551615\r\n\r\n{{}}",
        server.host()
    );
    let (status, _) = server.send_raw(request.as_bytes());
    assert_eq!(status, 413);
    assert_eq!(server.get_state().0, 200);
}

#[test]
fn idle_connection_does_not_block_other_clients() {
    let server = Server::start();
    let mut idle = TcpStream::connect(("127.0.0.1", server.port)).unwrap();
    idle.write_all(b"GET /api/state HTTP/1.1\r\n").unwrap(); // never finishes its headers
    let (status, _) = server.get_state();
    assert_eq!(status, 200);
    drop(idle);
}

#[test]
fn chunked_bodies_are_refused_and_header_names_are_case_insensitive() {
    let server = Server::start();
    let chunked = format!(
        "POST /api/reset HTTP/1.1\r\nHost: {}\r\nContent-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\n2\r\n{{}}\r\n0\r\n\r\n",
        server.host()
    );
    assert_eq!(server.send_raw(chunked.as_bytes()).0, 501);

    let lower_case = format!(
        "POST /api/reset HTTP/1.1\r\nhost: {}\r\ncontent-TYPE: application/json\r\nCONTENT-LENGTH: 2\r\n\r\n{{}}",
        server.host()
    );
    assert_eq!(server.send_raw(lower_case.as_bytes()).0, 200);
}

#[test]
fn cross_site_state_changes_are_rejected() {
    let server = Server::start();
    let text_plain = format!(
        "POST /api/reset HTTP/1.1\r\nHost: {}\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\n{{}}",
        server.host()
    );
    assert_eq!(server.send_raw(text_plain.as_bytes()).0, 415);

    let foreign_origin = format!(
        "POST /api/reset HTTP/1.1\r\nHost: {}\r\nOrigin: http://evil.example\r\nContent-Type: application/json\r\nContent-Length: 2\r\n\r\n{{}}",
        server.host()
    );
    assert_eq!(server.send_raw(foreign_origin.as_bytes()).0, 403);

    let same_origin = format!(
        "POST /api/reset HTTP/1.1\r\nHost: {host}\r\nOrigin: http://{host}\r\nContent-Type: application/json\r\nContent-Length: 2\r\n\r\n{{}}",
        host = server.host()
    );
    assert_eq!(server.send_raw(same_origin.as_bytes()).0, 200);
}

#[test]
fn foreign_host_header_is_rejected() {
    let server = Server::start();
    let rebinding = format!("GET /api/state HTTP/1.1\r\nHost: evil.example:{}\r\n\r\n", server.port);
    assert_eq!(server.send_raw(rebinding.as_bytes()).0, 403);
    let missing = "GET /api/state HTTP/1.1\r\n\r\n";
    assert_eq!(server.send_raw(missing.as_bytes()).0, 403);
}

#[test]
fn utf8_text_round_trips_unchanged() {
    let server = Server::start();
    let layer_id = server.first_layer_id();
    // Raw UTF-8 plus \u escapes (including a surrogate pair) that must decode to the same text.
    let json = format!(
        "{{\"layer_id\":{},\"name\":\"Utf8Rule\",\"body\":\"true // café ✓ 𝄞 \\u00e9 \\ud834\\udd1e\"}}",
        layer_id
    );
    let (status, body) = server.send_json("POST", "/api/rules", &json);
    assert_eq!(status, 200, "{}", body);
    assert!(body.contains("true // café ✓ 𝄞 é 𝄞"), "body not preserved: {}", body);

    // Saving the same text again must not double-encode it.
    let rule_id: i64 = body
        .split("\"name\":\"Utf8Rule\"")
        .next()
        .and_then(|before| before.rsplit("{\"id\":").next())
        .and_then(|rest| rest.split(',').next())
        .and_then(|id| id.parse().ok())
        .expect("rule id");
    let json = "{\"name\":\"Utf8Rule\",\"body\":\"true // café ✓ 𝄞 é 𝄞\"}";
    let (status, body) = server.send_json("PUT", &format!("/api/rules/{}", rule_id), json);
    assert_eq!(status, 200, "{}", body);
    assert!(body.contains("true // café ✓ 𝄞 é 𝄞"));
}

#[test]
fn control_characters_in_fragments_are_rejected_and_errors_stay_valid_json() {
    let server = Server::start();
    let layer_id = server.first_layer_id();
    let json = format!("{{\"layer_id\":{},\"name\":\"Ctl\",\"body\":\"true // a\\u0001b\\u001fc\"}}", layer_id);
    let (status, body) = server.send_json("POST", "/api/rules", &json);
    assert_eq!(status, 400, "{}", body);
    assert!(!body.bytes().any(|b| b < 0x20), "raw control character in JSON output: {:?}", body);
}

/// A NUL inside a comment used to truncate the stored text on read-back, so a second rule
/// could close the dangling comment and inject a live `rule INJECTED`.
#[test]
fn nul_byte_cannot_smuggle_spec_source() {
    let server = Server::start();
    let layer_id = server.first_layer_id();
    let with_nul = format!("{{\"layer_id\":{},\"name\":\"A\",\"body\":\"true /* \\u0000 */\"}}", layer_id);
    assert_eq!(server.send_json("POST", "/api/rules", &with_nul).0, 400);
    let closer = format!(
        "{{\"layer_id\":{},\"name\":\"B\",\"body\":\"true // */ }} rule INJECTED {{ false\"}}",
        layer_id
    );
    server.send_json("POST", "/api/rules", &closer);
    // `rule INJECTED { false }` would contradict every other rule if it were live.
    let (_, state) = server.get_state();
    assert!(!state.contains("RULE_CONTRADICTION"), "injected rule went live: {}", state);
    assert!(!state.contains("\"ok\":false"), "spec no longer verifies: {}", state);
}

#[test]
fn injection_through_rule_body_or_name_is_rejected() {
    let server = Server::start();
    let layer_id = server.first_layer_id();
    let injected_body = format!(
        "{{\"layer_id\":{},\"name\":\"Evil\",\"body\":\"true }}\\n}}\\nlayer zzz\"}}",
        layer_id
    );
    assert_eq!(server.send_json("POST", "/api/rules", &injected_body).0, 400);
    let injected_name = format!("{{\"layer_id\":{},\"name\":\"x {{ true }} rule y\",\"body\":\"true\"}}", layer_id);
    assert_eq!(server.send_json("POST", "/api/rules", &injected_name).0, 400);

    let (_, state) = server.get_state();
    assert!(!state.contains("zzz"));
    assert!(!state.contains("\"ok\":false"), "seed layers should still verify: {}", state);
}

#[test]
fn malformed_json_is_rejected() {
    let server = Server::start();
    let layer_id = server.first_layer_id();
    for bad in [
        format!("{{\"layer_id\":{},\"name\":\"R\",\"body\":\"true\"", layer_id), // missing '}'
        format!("{{\"layer_id\":{}.5,\"name\":\"R\",\"body\":\"true\"}}", layer_id),
        "{\"layer_id\":tXYZ,\"name\":\"R\",\"body\":\"true\"}".to_string(),
        format!("{{\"layer_id\":{},\"name\":\"R\",\"body\":\"true\"}} trailing", layer_id),
        "{\"layer_id\":01,\"name\":\"R\",\"body\":\"true\"}".to_string(),
        "{\"layer_id\":007,\"name\":\"R\",\"body\":\"true\"}".to_string(),
        "{\"layer_id\":-00,\"name\":\"R\",\"body\":\"true\"}".to_string(),
    ] {
        assert_eq!(server.send_json("POST", "/api/rules", &bad).0, 400, "accepted {:?}", bad);
    }
}

#[test]
fn import_refuses_specs_that_do_not_check() {
    let server = Server::start();
    let typo = "layer product\\nresource R { states { A, B } initial A }\\n\
                layer eng refines product\\nrefine resource R { states { C } map C -> A map Typo -> B }\\n";
    let (status, body) = server.send_json("POST", "/api/import", &format!("{{\"bspec\":\"{}\"}}", typo));
    assert_eq!(status, 400, "{}", body);
    assert!(body.contains("Typo"), "{}", body);
    let (_, state) = server.get_state();
    assert!(state.contains("\"name\":\"analysis\""), "seed data was replaced: {}", state);
}

/// A client that trickles bytes slowly enough to dodge any per-read timeout must still be
/// cut off once the whole-request deadline passes, freeing its connection slot.
#[test]
fn slow_trickling_request_hits_the_request_deadline() {
    let server = Server::start();
    let mut slow = TcpStream::connect(("127.0.0.1", server.port)).unwrap();
    slow.set_read_timeout(Some(Duration::from_millis(100))).unwrap();
    let started = std::time::Instant::now();
    let mut response = Vec::new();
    for byte in b"GET /api/state HTTP/1.1\r\nX-Slow: ".iter().chain(std::iter::repeat(&b'a')) {
        if slow.write_all(&[*byte]).is_err() {
            break;
        }
        let mut buf = [0u8; 512];
        match slow.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                response.extend_from_slice(&buf[..n]);
                break;
            }
            Err(_) => {} // nothing yet; keep trickling (one byte per ~1.1 s)
        }
        std::thread::sleep(Duration::from_secs(1));
        assert!(started.elapsed() < Duration::from_secs(25), "slow request was never cut off");
    }
    let elapsed = started.elapsed();
    assert!(elapsed >= Duration::from_secs(14), "cut off too early: {:?}", elapsed);
    let text = String::from_utf8_lossy(&response);
    assert!(text.is_empty() || text.contains(" 408 "), "{}", text);
}

/// Id of the JSON object whose `"name"` member is `name`, searching from `section`.
fn id_named(state: &str, section: &str, name: &str) -> i64 {
    let tail = state.split(&format!("\"{}\":[", section)).nth(1).expect("section");
    let before = tail.split(&format!("\"name\":\"{}\"", name)).next().unwrap();
    before.rsplit("\"id\":").next().unwrap().split(',').next().unwrap().parse().unwrap()
}

#[test]
fn writes_that_break_the_whole_spec_are_rolled_back() {
    let server = Server::start();
    let (status, body) = server.send_json("POST", "/api/layers", "{\"name\":\"selfy\",\"parent_name\":\"selfy\"}");
    assert_eq!(status, 400, "{}", body);
    assert!(body.contains("change rejected"), "{}", body);

    let (_, state) = server.get_state();
    let base_account = id_named(&state, "resources", "Account");
    let json = format!("{{\"resource_id\":{},\"name\":\"Gone\",\"mapped_to\":\"Active\"}}", base_account);
    let (status, body) = server.send_json("POST", "/api/resource_states", &json);
    assert_eq!(status, 400, "{}", body);

    let (_, state) = server.get_state();
    assert!(!state.contains("selfy") && !state.contains("\"Gone\""), "{}", state);
    assert!(!state.contains("\"ok\":false"), "seed layers should still verify: {}", state);
}

#[test]
fn layers_can_be_deleted_leaves_first() {
    let server = Server::start();
    let (_, state) = server.get_state();
    let product = id_named(&state, "layers", "product");
    let engineering = id_named(&state, "layers", "engineering");
    // `analysis` still refines `product`, so deleting it would break resolution.
    assert_eq!(server.send_json("DELETE", &format!("/api/layers/{}", product), "{}").0, 400);
    let (status, body) = server.send_json("DELETE", &format!("/api/layers/{}", engineering), "{}");
    assert_eq!(status, 200, "{}", body);
    assert!(!body.contains("\"name\":\"engineering\""), "{}", body);
    assert_eq!(server.send_json("DELETE", &format!("/api/layers/{}", engineering), "{}").0, 404);
}

#[test]
fn updates_and_deletes_of_missing_rows_are_404() {
    let server = Server::start();
    assert_eq!(server.send_json("PUT", "/api/rules/999999", "{\"name\":\"R\",\"body\":\"true\"}").0, 404);
    assert_eq!(server.send_json("DELETE", "/api/rules/999999", "{}").0, 404);
    assert_eq!(server.send_json("PUT", "/api/action_branches/999999", "{\"body_txt\":\"\"}").0, 404);
    assert_eq!(server.send_json("PUT", "/api/actions/999999/faults", "{\"faults_csv\":\"\"}").0, 404);
    assert_eq!(server.send_json("DELETE", "/api/delegations/999999", "{}").0, 404);
}

#[test]
fn layer_count_and_import_size_are_capped() {
    let server = Server::start();
    let mut source = String::from("layer l0\\nresource R { states { A } initial A }\\n");
    for i in 1..=64 {
        source.push_str(&format!("layer l{} refines l{}\\n", i, i - 1));
    }
    let (status, body) = server.send_json("POST", "/api/import", &format!("{{\"bspec\":\"{}\"}}", source));
    assert_eq!(status, 400, "{}", body);
    assert!(body.contains("at most 64"), "{}", body);

    let huge = format!("{{\"bspec\":\"{}\"}}", "/".repeat(1024 * 1024 + 1));
    let (status, body) = server.send_json("POST", "/api/import", &huge);
    assert_eq!(status, 400, "{}", body);
}

/// `"elapsed_ms"` of every layer, in order (`null` while a layer is not verified yet).
fn verify_timings(state: &str) -> Vec<String> {
    state.split("\"elapsed_ms\":").skip(1).map(|t| t.split(',').next().unwrap().to_string()).collect()
}

/// Polls until every layer has been verified (the shown one on demand, the others in the
/// background) and returns that state.
fn state_when_all_verified(server: &Server, path: &str) -> String {
    let started = std::time::Instant::now();
    loop {
        let (status, state) = server.send_raw(format!("GET {} HTTP/1.1\r\nHost: {}\r\n\r\n", path, server.host()).as_bytes());
        assert_eq!(status, 200, "{}", state);
        if !state.contains("\"status\":\"pending\"") {
            return state;
        }
        assert!(started.elapsed() < Duration::from_secs(30), "layers stay pending: {}", state);
        std::thread::sleep(Duration::from_millis(100));
    }
}

/// Verification results are reused until the spec changes, so repeated GETs do not
/// re-verify (the cached report keeps its original timing).
#[test]
fn state_reads_reuse_cached_verification() {
    let server = Server::start();
    let first = verify_timings(&state_when_all_verified(&server, "/api/state"));
    let second = verify_timings(&server.get_state().1);
    assert_eq!(first.len(), 3);
    assert_eq!(first, second);
}

/// Only the layer named by `?layer=` carries errors and findings; the others are summaries.
#[test]
fn state_details_only_the_requested_layer() {
    let server = Server::start();
    let state = state_when_all_verified(&server, "/api/state?layer=analysis");
    let details: Vec<&str> = state.split("\"details\":").skip(1).map(|t| &t[..4]).collect();
    assert_eq!(details, ["fals", "true", "fals"], "{}", state);
    let state = state_when_all_verified(&server, "/api/state?layer=no_such_layer");
    let details: Vec<&str> = state.split("\"details\":").skip(1).map(|t| &t[..4]).collect();
    assert_eq!(details, ["true", "fals", "fals"], "unknown layers fall back to the first: {}", state);
}

/// A 64-layer spec whose every view has many findings: the state response must stay small
/// (only the shown layer's findings, capped) and come back promptly.
#[test]
fn many_layers_with_many_findings_give_a_bounded_state() {
    let server = Server::start();
    let mut source = String::from("layer l0\\nresource R { states { A, B } initial A v: int }\\n");
    for i in 0..40 {
        // No NotFound/Unauthorized handling and an unguarded decrement: several findings each.
        source.push_str(&format!("action Act{}(r: R) {{ on Ok {{ tx locks(r) {{ r.v = r.v - 1 }} }} }}\\n", i));
    }
    source.push_str("rule Pos { forall r: R => r.v >= 0 }\\n");
    for i in 1..64 {
        source.push_str(&format!("layer l{} refines l{}\\n", i, i - 1));
    }
    let started = std::time::Instant::now();
    let (status, body) = server.send_json("POST", "/api/import", &format!("{{\"bspec\":\"{}\"}}", source));
    assert_eq!(status, 200, "{}", body);
    // Only the shown layer is waited for: the others may be left to verify on demand.
    let state = loop {
        let (status, state) = server.send_raw(format!("GET /api/state?layer=l63 HTTP/1.1\r\nHost: {}\r\n\r\n", server.host()).as_bytes());
        assert_eq!(status, 200, "{}", state);
        if state.split("\"name\":\"l63\"").nth(1).unwrap().contains("\"details\":true") {
            break state;
        }
        assert!(started.elapsed() < Duration::from_secs(60), "l63 stays pending");
    };
    assert!(started.elapsed() < Duration::from_secs(60), "took {:?}", started.elapsed());

    let shown = state.split("\"name\":\"l63\"").nth(1).unwrap();
    let count: usize = shown.split("\"finding_count\":").nth(1).unwrap().split(',').next().unwrap().parse().unwrap();
    assert!(count > 50, "expected many findings, got {}", count);
    assert_eq!(state.matches("\"kind\":").count(), 50, "only the shown layer's first 50 findings are sent");
    assert!(state.len() < 200_000, "state is {} bytes", state.len());
}

#[test]
fn responses_forbid_framing() {
    let server = Server::start();
    let response = server.send_raw_full(format!("GET / HTTP/1.1\r\nHost: {}\r\n\r\n", server.host()).as_bytes());
    let head = response.split("\r\n\r\n").next().unwrap();
    assert!(head.contains("X-Frame-Options: DENY"), "{}", head);
    assert!(head.contains("Content-Security-Policy: frame-ancestors 'none'"), "{}", head);
    for directive in [
        "default-src 'self'",
        "script-src 'self' 'unsafe-inline'",
        "style-src 'self' 'unsafe-inline'",
        "img-src 'self' data:",
        "connect-src 'self'",
    ] {
        assert!(head.contains(directive), "missing CSP directive {:?} in:\n{}", directive, head);
    }
}

/// An import request for a spec whose one action has `10 * size` `if` arms writing two rows
/// that may be the same row; with 160 its checks run for over a minute in the debug build the
/// tests use (about 15 s in release), well past the 10 s view and 20 s optimize budgets.
fn slow_spec_json(size: usize) -> String {
    let mut source = String::from(
        "layer base\\nresource Account { states { Active } initial Active balance: int note: int }\\n\
         rule NonNeg { forall a: Account => a.balance >= 0 }\\n\
         action W(a: Account, c: Account) {\\n on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\\n on Ok {\\n  tx \\\"T\\\" locks(a, c) {\\n",
    );
    for i in 0..10 * size {
        source.push_str(&format!("   if a.note == {} {{ a.balance = a.balance + 1 c.balance = c.balance - 1 }}\\n", i));
    }
    source.push_str("  }\\n }\\n}\\n");
    format!("{{\"bspec\":\"{}\"}}", source)
}

/// The first layer's `"status"`.
fn first_layer_status(state: &str) -> String {
    state.split("\"verify\":{\"status\":\"").nth(1).unwrap().split('"').next().unwrap().to_string()
}

/// A view whose checks would run for minutes is reported as `budget_exceeded` once its 10 s
/// budget is spent, and a newer version of the spec does not wait for the old one.
#[test]
fn a_slow_view_stops_at_its_budget_and_newer_versions_are_verified_promptly() {
    let server = Server::start();
    let started = std::time::Instant::now();
    let (status, body) = server.send_json("POST", "/api/import", &slow_spec_json(160));
    assert_eq!(status, 200, "{}", body);
    let state = loop {
        let (_, state) = server.get_state();
        if first_layer_status(&state) != "pending" {
            break state;
        }
        assert!(started.elapsed() < Duration::from_secs(30), "still pending after {:?}", started.elapsed());
    };
    assert_eq!(first_layer_status(&state), "budget_exceeded");
    assert!(started.elapsed() < Duration::from_secs(20), "budget overrun: {:?}", started.elapsed());

    // A new slow version starts verifying; the trivial one right after it must not wait.
    let (status, _) = server.send_json("POST", "/api/import", &slow_spec_json(161));
    assert_eq!(status, 200);
    let started = std::time::Instant::now();
    let (status, state) = server.send_json("POST", "/api/import", "{\"bspec\":\"layer base\\nresource R { states { A } initial A }\\n\"}");
    assert_eq!(status, 200, "{}", state);
    let state = if first_layer_status(&state) == "pending" { state_when_all_verified(&server, "/api/state") } else { state };
    assert_eq!(first_layer_status(&state), "verified");
    assert!(started.elapsed() < Duration::from_secs(5), "the new version waited {:?}", started.elapsed());
}

/// `/api/optimize` verifies off the DB thread: while it works on a slow spec, other requests
/// are served, and it gives up after its budget without changing anything.
#[test]
fn optimizing_does_not_hold_up_other_requests() {
    let server = Server::start();
    // The optimizer verifies the spec twice within its 20 s budget: at size 160 one release
    // verification takes about 10 s, so both can finish in time on a quiet machine and the
    // optimization succeeds. At 240 one verification alone outlasts the budget.
    assert_eq!(server.send_json("POST", "/api/import", &slow_spec_json(240)).0, 200);
    let port = server.port;
    let optimizer = std::thread::spawn(move || {
        let request = format!(
            "POST /api/optimize HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nContent-Type: application/json\r\nContent-Length: 2\r\n\r\n{{}}",
            port
        );
        let mut stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(120))).unwrap();
        stream.write_all(request.as_bytes()).unwrap();
        let mut response = String::new();
        stream.read_to_string(&mut response).unwrap();
        response
    });
    std::thread::sleep(Duration::from_millis(500));
    for _ in 0..5 {
        let started = std::time::Instant::now();
        let (status, _) = server.send_raw(format!("GET / HTTP/1.1\r\nHost: {}\r\n\r\n", server.host()).as_bytes());
        assert_eq!(status, 200);
        assert!(started.elapsed() < Duration::from_secs(2), "a GET waited {:?} for the optimizer", started.elapsed());
        std::thread::sleep(Duration::from_millis(500));
    }
    let response = optimizer.join().unwrap();
    assert!(response.starts_with("HTTP/1.1 400"), "{}", response);
    assert!(response.contains("time budget"), "{}", response);
}

#[test]
fn optimizing_the_example_reports_its_changes() {
    let server = Server::start();
    let (status, body) = server.send_json("POST", "/api/optimize", "{}");
    assert_eq!(status, 200, "{}", body);
    assert!(body.contains("\"opt_changes\":["), "{}", body);
}

/// A system that still owns actions cannot be deleted: its `system X` line before them would
/// declare it again, so the delete would "succeed" while the system stayed.
#[test]
fn systems_that_own_flows_cannot_be_deleted() {
    let server = Server::start();
    let (_, state) = server.get_state();
    let ledger = id_named(&state, "systems", "Ledger");
    let (status, body) = server.send_json("DELETE", &format!("/api/systems/{}", ledger), "{}");
    assert_eq!(status, 409, "{}", body);
    assert!(body.contains("still owns"), "{}", body);

    let layer_id = server.first_layer_id();
    let (_, state) = server.send_json("POST", "/api/systems", &format!("{{\"layer_id\":{},\"name\":\"Idle\"}}", layer_id));
    let idle = id_named(&state, "systems", "Idle");
    let (status, body) = server.send_json("DELETE", &format!("/api/systems/{}", idle), "{}");
    assert_eq!(status, 200, "{}", body);
    assert!(!body.contains("Idle"), "{}", body);
}

#[test]
fn head_responses_have_no_body_and_bad_ids_are_not_found() {
    let server = Server::start();
    let response = server.send_raw_full(format!("HEAD /api/state HTTP/1.1\r\nHost: {}\r\n\r\n", server.host()).as_bytes());
    let (head, body) = response.split_once("\r\n\r\n").unwrap();
    assert!(head.starts_with("HTTP/1.1 200"), "{}", head);
    assert!(!head.contains("Content-Length: 0\r"), "the length of the GET body is announced: {}", head);
    assert!(body.is_empty(), "HEAD response has a body of {} bytes", body.len());

    assert_eq!(server.send_raw(format!("GET /api/layers/abc HTTP/1.1\r\nHost: {}\r\n\r\n", server.host()).as_bytes()).0, 404);
    assert_eq!(server.send_json("DELETE", "/api/rules/abc", "{}").0, 404);
}

/// Another process's connection holding an exclusive lock on a DB file until dropped.
struct ExclusiveLock(*mut std::ffi::c_void);

#[link(name = "sqlite3")]
extern "C" {
    fn sqlite3_open(filename: *const std::ffi::c_char, db: *mut *mut std::ffi::c_void) -> i32;
    fn sqlite3_exec(db: *mut std::ffi::c_void, sql: *const std::ffi::c_char, cb: usize, arg: usize, err: usize) -> i32;
    fn sqlite3_close(db: *mut std::ffi::c_void) -> i32;
}

impl ExclusiveLock {
    fn take(path: &std::path::Path) -> ExclusiveLock {
        let path = std::ffi::CString::new(path.to_str().unwrap()).unwrap();
        let mut handle = std::ptr::null_mut();
        // SAFETY: valid C strings; the handle is closed on drop.
        unsafe {
            assert_eq!(sqlite3_open(path.as_ptr(), &mut handle), 0, "open the DB");
            let lock = ExclusiveLock(handle);
            assert_eq!(sqlite3_exec(handle, c"BEGIN EXCLUSIVE;".as_ptr(), 0, 0, 0), 0, "lock the DB");
            lock
        }
    }
}

impl Drop for ExclusiveLock {
    fn drop(&mut self) {
        // SAFETY: the handle came from sqlite3_open; closing rolls the transaction back.
        unsafe { sqlite3_close(self.0) };
    }
}

/// The studio page is static, so it loads at once even while another process holds the DB
/// locked (it used to be served by the DB thread, inside a transaction: 503 after the
/// lock timeout).
#[test]
fn the_page_loads_while_another_process_locks_the_db() {
    let server = Server::start();
    let _lock = ExclusiveLock::take(&server.db_path);
    for target in ["/", "/index.html"] {
        let started = std::time::Instant::now();
        let (status, body) = server.send_raw(format!("GET {} HTTP/1.1\r\nHost: {}\r\n\r\n", target, server.host()).as_bytes());
        assert_eq!(status, 200, "{}: {}", target, body);
        assert!(body.contains("<html") || body.contains("<!DOCTYPE"), "{}: not the page", target);
        // Well under the server's 5 s busy timeout, so the DB was not waited for.
        assert!(started.elapsed() < Duration::from_secs(2), "{} took {:?}", target, started.elapsed());
    }
    let head = server.send_raw_full(format!("HEAD / HTTP/1.1\r\nHost: {}\r\n\r\n", server.host()).as_bytes());
    assert!(head.starts_with("HTTP/1.1 200") && head.ends_with("\r\n\r\n"), "{}", head);
}

/// Every state response carries a sequence number that grows with every write, so a client
/// can drop a response overtaken by a later one.
#[test]
fn state_responses_are_ordered_by_a_sequence_number() {
    let server = Server::start();
    let seq = |state: &str| -> u64 { state.split("\"state_seq\":").nth(1).unwrap().split(['}', ',']).next().unwrap().parse().unwrap() };
    let (_, first) = server.get_state();
    let (_, again) = server.get_state();
    assert_eq!(seq(&first), seq(&again));
    let layer_id = server.first_layer_id();
    let (_, written) = server.send_json("POST", "/api/rules", &format!("{{\"layer_id\":{},\"name\":\"Seq\",\"body\":\"true\"}}", layer_id));
    assert!(seq(&written) > seq(&first), "{}", written);
}

/// The JSON string starting at `text` (just after its opening quote), decoded; enough for
/// the escapes the server writes.
fn decode_json_string(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '"' => return out,
            '\\' => match chars.next().expect("escape") {
                'n' => out.push('\n'),
                't' => out.push('\t'),
                'r' => out.push('\r'),
                'u' => {
                    let hex: String = chars.by_ref().take(4).collect();
                    out.push(char::from_u32(u32::from_str_radix(&hex, 16).unwrap()).expect("BMP escape"));
                }
                other => out.push(other),
            },
            c => out.push(c),
        }
    }
    panic!("unterminated JSON string");
}

/// The whole spec the studio shows: every layer's `"bspec"`, in order.
fn studio_spec(state: &str) -> String {
    state.split(",\"bspec\":\"").skip(1).map(decode_json_string).collect()
}

/// Runs `bspec-rs diff --layer <layer> old new` and returns (exit code, stdout).
fn run_diff(layer: &str, old: &std::path::Path, new: &std::path::Path) -> (Option<i32>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args(["diff", "--layer", layer])
        .arg(old)
        .arg(new)
        .output()
        .expect("run diff");
    (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned())
}

/// The seeded example, and the one `/api/reset` restores, is the banking example of
/// `examples/layered`: `diff` finds no breaking change either way, for every layer's file.
/// The seed used to store `on X("")` for every `on X`, which `diff` reported as 43 changes.
#[test]
fn the_seeded_and_reset_example_is_the_layered_example() {
    let server = Server::start();
    let examples = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/layered");
    let dir = std::env::temp_dir().join(format!("bspec-web-seed-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let seeded = server.get_state().1;
    let (status, reset) = server.send_json("POST", "/api/reset", "{}");
    assert_eq!(status, 200, "{}", reset);
    for (name, state) in [("seeded", seeded), ("reset", reset)] {
        let studio = dir.join(format!("{}.bspec", name));
        std::fs::write(&studio, studio_spec(&state)).unwrap();
        for layer in ["product", "analysis", "engineering"] {
            let example = examples.join(format!("{}.bspec", layer));
            for (old, new) in [(&example, &studio), (&studio, &example)] {
                let (code, stdout) = run_diff(layer, old, new);
                assert_eq!(code, Some(0), "{} vs {}:\n{}", old.display(), new.display(), stdout);
                assert!(stdout.contains("no breaking changes"), "{}", stdout);
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The studio stores a single document and does not read the files an `import` line names,
/// so such an import is refused with a reason instead of storing the spec without them.
#[test]
fn imports_with_import_lines_are_refused() {
    let server = Server::start();
    let json = "{\"bspec\":\"import \\\"analysis.bspec\\\"\\nlayer eng refines analysis\\n\"}";
    let (status, body) = server.send_json("POST", "/api/import", json);
    assert_eq!(status, 400, "{}", body);
    assert!(body.contains("import \\\"analysis.bspec\\\"") && body.contains("single document"), "{}", body);
    let (_, state) = server.get_state();
    assert!(state.contains("\"name\":\"analysis\""), "seed data was replaced: {}", state);
}

/// Ids of every JSON object in `section` whose `"name"` member is `name`, in order.
fn ids_named(state: &str, section: &str, name: &str) -> Vec<i64> {
    let tail = state.split(&format!("\"{}\":[", section)).nth(1).expect("section");
    let pieces: Vec<&str> = tail.split(&format!("\"name\":\"{}\"", name)).collect();
    pieces[..pieces.len() - 1]
        .iter()
        .map(|before| before.rsplit("\"id\":").next().unwrap().split(',').next().unwrap().parse().unwrap())
        .collect()
}

fn import_json(source: &str) -> String {
    format!("{{\"bspec\":\"{}\"}}", source.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n"))
}

/// Actions and events can be deleted (with their outcomes), so a system owning them can be
/// emptied and deleted too. An action a child still refines is not deleted (409). `action
/// S.H` after a `system T` line is S's, not T's: T owns nothing and can be deleted right away.
#[test]
fn actions_and_events_can_be_deleted_and_then_their_system() {
    let server = Server::start();
    let source = "layer base\nresource R { states { A } initial A }\nsystem S\nsystem T\n\
                  action S.H(r: R) { on Ok }\nevent S.E(r: R) { on A }\n\
                  layer child refines base\nrefine action S.H { on Ok }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", state);
    assert!(state.contains("\"system_name\":\"S\",\"name\":\"S.H\""), "{}", state);

    let delete = |path: String| server.send_json("DELETE", &path, "{}");
    let (status, body) = delete(format!("/api/systems/{}", id_named(&state, "systems", "T")));
    assert_eq!(status, 200, "T owns nothing: {}", body);
    let (status, body) = delete(format!("/api/systems/{}", id_named(&state, "systems", "S")));
    assert_eq!(status, 409, "{}", body);

    let [base_action, refinement] = ids_named(&state, "actions", "S.H")[..] else { panic!("{}", state) };
    let (status, body) = delete(format!("/api/actions/{}", base_action));
    assert_eq!(status, 409, "the child still refines it: {}", body);
    assert!(body.contains("refine action S.H (layer child)"), "{}", body);
    assert_eq!(delete(format!("/api/actions/{}", refinement)).0, 200);
    let (status, body) = delete(format!("/api/actions/{}", base_action));
    assert_eq!(status, 200, "{}", body);
    assert!(!body.contains("S.H"), "{}", body);
    assert_eq!(delete(format!("/api/actions/{}", base_action)).0, 404);
    assert_eq!(delete("/api/actions/abc".to_string()).0, 404);

    let event = id_named(&state, "events", "S.E");
    assert_eq!(delete(format!("/api/events/{}", event)).0, 200);
    assert_eq!(delete(format!("/api/events/{}", event)).0, 404);
    let (status, body) = delete(format!("/api/systems/{}", id_named(&state, "systems", "S")));
    assert_eq!(status, 200, "{}", body);
}

/// The studio sends the `state_seq` it filled the import dialog from: an import based on a
/// spec that was written since is refused (409) instead of discarding that write. Without a
/// base, the response says how many writes it replaced.
#[test]
fn imports_based_on_an_old_spec_are_refused() {
    let server = Server::start();
    let member = |state: &str, key: &str| -> u64 {
        state.split(&format!("\"{}\":", key)).nth(1).unwrap().split(['}', ',']).next().unwrap().parse().unwrap()
    };
    let (_, opened) = server.get_state();
    let layer_id = server.first_layer_id();
    let (status, _) = server.send_json("POST", "/api/rules", &format!("{{\"layer_id\":{},\"name\":\"Mine\",\"body\":\"true\"}}", layer_id));
    assert_eq!(status, 200);

    let source = "layer base\nresource R { states { A } initial A }\n";
    let based_on = |state: &str| {
        let json = import_json(source);
        format!(
            "{},\"base_state_seq\":{},\"base_server_id\":{}}}",
            &json[..json.len() - 1],
            member(state, "state_seq"),
            member(state, "server_id")
        )
    };
    let (status, body) = server.send_json("POST", "/api/import", &based_on(&opened));
    assert_eq!(status, 409, "{}", body);
    assert!(body.contains("changed since you opened the import dialog"), "{}", body);
    assert!(server.get_state().1.contains("\"name\":\"Mine\""), "the refused import replaced the spec");

    let (status, body) = server.send_json("POST", "/api/import", &based_on(&server.get_state().1));
    assert_eq!(status, 200, "{}", body);
    assert_eq!(member(&body, "overwritten_writes"), 0);
    let (status, body) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", body);
    assert_eq!(member(&body, "overwritten_writes"), 0);
}

/// A refused write changes nothing, so it does not move `state_seq` either: the server keeps
/// the state it had (and what it knows about it) instead of reading the spec again.
#[test]
fn refused_writes_leave_the_state_sequence_alone() {
    let server = Server::start();
    let seq = |state: &str| -> u64 { state.split("\"state_seq\":").nth(1).unwrap().split(['}', ',']).next().unwrap().parse().unwrap() };
    let (_, before) = server.get_state();
    let (status, body) = server.send_json("POST", "/api/layers", "{\"name\":\"selfy\",\"parent_name\":\"selfy\"}");
    assert_eq!(status, 400, "{}", body);
    let (_, after) = server.get_state();
    assert_eq!(seq(&after), seq(&before));
}

/// The `state_seq` member of a state response.
fn state_seq(state: &str) -> u64 {
    state.split("\"state_seq\":").nth(1).unwrap().split(['}', ',']).next().unwrap().parse().unwrap()
}

/// The JSON object (as text, up to its first nested array) of the `section` entry named `name`.
fn object_named<'s>(state: &'s str, section: &str, name: &str) -> &'s str {
    let tail = state.split(&format!("\"{}\":[", section)).nth(1).expect("section");
    let start = tail.find(&format!("\"name\":\"{}\"", name)).unwrap_or_else(|| panic!("no {} named {}: {}", section, name, state));
    let object = &tail[start..];
    &object[..object.find("\"branches\":[").or_else(|| object.find('}')).unwrap()]
}

/// A reference means what it means in the layer that wrote it: the base layer's `calls F`
/// is `Vendor.F` (the only `F` the base sees) in every view, even below a leaf that adds an
/// unowned `F`. The state carries those resolved targets, so the studio's graphs need not
/// (and must not) guess them from the names of the displayed view.
#[test]
fn state_carries_references_resolved_in_the_layer_that_wrote_them() {
    let server = Server::start();
    let source = "layer base\nresource R { states { A } initial A }\n\
                  system Vendor\naction F(r: R) { on Ok }\nevent E(r: R) { on A }\n\
                  system Pay\naction Caller(r: R) calls F { on Ok spawns E { call F(r) } }\n\
                  layer leaf refines base\ngroup G\naction F(r: R) { on Ok }\n\
                  permission P on Vendor.F(actor, r) { actor in G }\nrefine action Caller { on Ok }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", state);
    let caller = object_named(&state, "actions", "Caller");
    assert!(caller.contains("\"resolved\":{\"canonical_name\":\"Pay.Caller\",\"calls\":[\"Vendor.F\"]}"), "{}", caller);
    assert!(state.contains("\"resolved\":{\"calls\":[\"Vendor.F\"],\"spawns\":[\"Vendor.E\"]}"), "{}", state);
    assert!(state.contains("\"action_name\":\"Vendor.F\",\"resolved_action\":\"Vendor.F\""), "{}", state);
    let leaf_f = &state[state.rfind("\"name\":\"F\"").unwrap()..];
    assert!(leaf_f.starts_with("\"name\":\"F\",\"is_refinement\":false"), "{}", leaf_f);
    assert!(leaf_f.contains("\"resolved\":{\"canonical_name\":\"F\""), "{}", leaf_f);
    let refinement = &state[state.rfind("\"name\":\"Caller\"").unwrap()..];
    assert!(refinement.contains("\"is_refinement\":true"), "{}", refinement);
    assert!(refinement.contains("\"resolved\":{\"canonical_name\":\"Pay.Caller\""), "{}", refinement);
}

/// `bspec-rs load` into the DB of a running studio (another SQLite connection) is noticed:
/// the studio shows the loaded spec, `state_seq` moves on, and an import based on the state
/// shown before the load is refused instead of overwriting the loaded spec.
#[test]
fn specs_loaded_by_another_process_are_picked_up() {
    let server = Server::start();
    let (_, before) = server.get_state();
    let spec_path = server.db_path.with_extension("loaded.bspec");
    std::fs::write(&spec_path, "layer outside\nresource Loaded { states { A } initial A }\n").unwrap();
    let load = Command::new(env!("CARGO_BIN_EXE_bspec-rs")).arg("load").arg("--db").arg(&server.db_path).arg(&spec_path).output().expect("run load");
    let _ = std::fs::remove_file(&spec_path);
    assert!(load.status.success(), "{}", String::from_utf8_lossy(&load.stderr));

    let (_, after) = server.get_state();
    assert!(after.contains("\"name\":\"Loaded\"") && !after.contains("\"name\":\"Account\""), "{}", after);
    assert!(state_seq(&after) > state_seq(&before), "{}", after);

    let server_id = before.split("\"server_id\":").nth(1).unwrap().split([',', '}']).next().unwrap();
    let json = import_json("layer stale\n");
    let stale = format!("{},\"base_state_seq\":{},\"base_server_id\":{}}}", &json[..json.len() - 1], state_seq(&before), server_id);
    let (status, body) = server.send_json("POST", "/api/import", &stale);
    assert_eq!(status, 409, "{}", body);

    // Writes go to the loaded spec's rows.
    let layer = id_named(&after, "layers", "outside");
    let (status, body) = server.send_json("POST", "/api/rules", &format!("{{\"layer_id\":{},\"name\":\"Mine\",\"body\":\"true\"}}", layer));
    assert_eq!(status, 200, "{}", body);
    assert!(body.contains("\"name\":\"Loaded\"") && body.contains("\"name\":\"Mine\""), "{}", body);
}

/// An action or event still referenced elsewhere (call, spawn, header list, permission,
/// refinement, delegation) is not deleted: 409 lists the referrers. References are resolved
/// in the layer that wrote them, so a leaf's own `F` that no reference means can go.
#[test]
fn referenced_actions_and_events_are_not_deleted() {
    let server = Server::start();
    let source = "layer base\ngroup G\nresource R { states { A } initial A }\n\
                  system Vendor\naction F(r: R) { on Ok }\nevent E(r: R) { on A }\n\
                  system Pay\naction Caller(r: R) calls F { on Ok }\n\
                  layer leaf refines base\nsystem Cli\naction F(r: R) { on Ok }\n\
                  permission P on Vendor.F(actor, r) { actor in G }\n\
                  action User(r: R) { on Ok { spawn Vendor.E(r) } }\n\
                  delegate to base { event Vendor.E }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", state);
    let [vendor_f, leaf_f] = ids_named(&state, "actions", "F")[..] else { panic!("{}", state) };
    let delete = |path: String| server.send_json("DELETE", &path, "{}");

    let (status, body) = delete(format!("/api/actions/{}", vendor_f));
    assert_eq!(status, 409, "{}", body);
    assert!(body.contains("action 'Vendor.F' is still referenced"), "{}", body);
    assert!(body.contains("header calls in action Pay.Caller (layer base)") && body.contains("permission P (layer leaf)"), "{}", body);
    let (status, body) = delete(format!("/api/events/{}", id_named(&state, "events", "E")));
    assert_eq!(status, 409, "{}", body);
    assert!(body.contains("spawn in action Cli.User (layer leaf)") && body.contains("delegation to base (layer leaf)"), "{}", body);

    let (status, body) = delete(format!("/api/actions/{}", leaf_f));
    assert_eq!(status, 200, "the base's `calls F` means Vendor.F: {}", body);
    let (_, state) = server.get_state();
    assert_eq!(ids_named(&state, "actions", "F"), [vendor_f], "the refused deletes changed nothing");
}

/// `state_seq` moves only when the state changes: a delete of a missing row or a request to
/// an unknown path changes nothing.
#[test]
fn writes_that_change_nothing_keep_the_state_sequence() {
    let server = Server::start();
    let (_, before) = server.get_state();
    assert_eq!(server.send_json("DELETE", "/api/rules/999999", "{}").0, 404);
    assert_eq!(server.send_json("POST", "/api/nothing", "{}").0, 404);
    assert_eq!(server.send_json("PUT", "/api/rules/999999", "{\"name\":\"R\",\"body\":\"true\"}").0, 404);
    let (_, after) = server.get_state();
    assert_eq!(state_seq(&after), state_seq(&before));
}

/// A `refine action` has no return type in the language, so setting one is refused rather
/// than stored and never rendered. Spawn lists accept qualified names like call lists do.
/// An import base without `base_state_seq` names no state to compare with, and one without
/// `base_server_id` may match a restarted server's restarted sequence: both refused.
#[test]
fn edits_are_validated_like_the_language() {
    let server = Server::start();
    let source = "layer base\nresource R { states { A } initial A }\nsystem Pay\n\
                  action F(r: R) { on Ok }\nevent E(r: R) { on A }\n\
                  layer leaf refines base\nrefine action Pay.F { on Ok }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", state);
    let (action, refinement) = (id_named(&state, "actions", "F"), id_named(&state, "actions", "Pay.F"));
    let (status, body) = server.send_json("PUT", &format!("/api/actions/{}/return_type", refinement), "{\"return_type\":\"int\"}");
    assert_eq!(status, 400, "{}", body);
    assert_eq!(server.send_json("PUT", &format!("/api/actions/{}/return_type", action), "{\"return_type\":\"int\"}").0, 200);

    let branch = format!("{{\"action_id\":{},\"category\":\"Timeout\",\"spawns_csv\":\"Pay.E\"}}", action);
    let (status, body) = server.send_json("POST", "/api/action_branches", &branch);
    assert_eq!(status, 200, "{}", body);
    assert!(body.contains("on Timeout spawns Pay.E"), "{}", body);
    let event = id_named(&state, "events", "E");
    let handler = format!("{{\"event_id\":{},\"state_name\":\"A\",\"spawns_csv\":\"Pay.E\"}}", event);
    let (status, body) = server.send_json("POST", "/api/event_handlers", &handler);
    assert_eq!(status, 200, "{}", body);

    let json = import_json(source);
    let (status, body) = server.send_json("POST", "/api/import", &format!("{},\"base_server_id\":1}}", &json[..json.len() - 1]));
    assert_eq!(status, 400, "{}", body);
    assert!(body.contains("'base_server_id' needs 'base_state_seq'"), "{}", body);
    let (_, current) = server.get_state();
    let seq_only = format!("{},\"base_state_seq\":{}}}", &json[..json.len() - 1], state_seq(&current));
    let (status, body) = server.send_json("POST", "/api/import", &seq_only);
    assert_eq!(status, 400, "{}", body);
    assert!(body.contains("'base_state_seq' needs 'base_server_id'"), "{}", body);
}

/// Runs the studio's graph and flow-diagram code (`src/ui.html`) in node on a state and
/// returns what it prints; `None` (test skipped) without node.
fn run_ui_script(state: &str, script: &str) -> Option<String> {
    let dir = std::env::temp_dir().join(format!("bspec-web-ui-{}-{:?}", std::process::id(), std::thread::current().id()));
    std::fs::create_dir_all(&dir).unwrap();
    let state_path = dir.join("state.json");
    std::fs::write(&state_path, state).unwrap();
    let harness = format!(
        r#"
const fs = require('fs');
const html = fs.readFileSync({ui:?}, 'utf8');
var STATE = JSON.parse(fs.readFileSync({state:?}, 'utf8'));
const grab = (start, end) => {{ const i = html.indexOf(start); return html.slice(i, html.indexOf(end, i)); }};
var GRAPH_SIM = {{ nodes: new Map(), systems: [], edges: [] }};
var ACTIVE_FLOW_ITEM = null, FLOW_CAM = {{ x: 0, y: 0, k: 1 }};
for (const stub of ['initCleanLayout', 'fitGraphCamera', 'wireGraphInteractions', 'drawGraphSvg', 'startGraphLoop', 'fitFlowCamera', 'wireFlowPanZoom'])
  globalThis[stub] = () => {{}};
for (const [start, end] of [['function getLayerByName', '// One delegated handler'], ['function canonicalMemberName', '// Compound layout'],
                            ['function parseFlowStmts', 'function applyFlowCamera']])
  (0, eval)(grab(start, end).replace(/^const /gm, 'var '));
{script}
"#,
        ui = concat!(env!("CARGO_MANIFEST_DIR"), "/src/ui.html"),
        state = state_path.to_str().unwrap(),
        script = script
    );
    let output = Command::new("node").arg("-e").arg(&harness).output();
    let _ = std::fs::remove_dir_all(&dir);
    match output {
        Err(_) => {
            eprintln!("node not found; skipping the UI check");
            None
        }
        Ok(output) => {
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            Some(String::from_utf8(output.stdout).unwrap())
        }
    }
}

/// The studio's system graph draws the edges layer resolution sees (the base layer's
/// `calls F` goes to `Vendor.F`, not to the leaf's unowned `F`) through all 40 layers of the
/// stack (it used to stop after 32), and its flow diagram keeps `on Timeout("")` and
/// `on Timeout` apart, as layer resolution does. A `refine action` branch replaces the
/// declared branch with the same outcome in the graph too: the leaf's `on Ok { }` drops the
/// base's `call F`, so the leaf view has no `Pay.G -> Vendor.F` edge (it used to draw the
/// calls of both branches).
#[test]
fn studio_graphs_follow_layer_resolution() {
    let server = Server::start();
    let mut source = String::from(
        "layer l0\nresource R { states { A } initial A }\nsystem Vendor\naction F(r: R) { on Timeout(\"\") on Ok }\n\
         system Pay\naction Caller(r: R) calls F { on Ok }\n",
    );
    for i in 1..40 {
        source.push_str(&format!("layer l{} refines l{}\n", i, i - 1));
    }
    source.push_str("action F(r: R) { on Ok }\nrefine action Vendor.F { on Timeout }\n");
    let (status, state) = server.send_json("POST", "/api/import", &import_json(&source));
    assert_eq!(status, 200, "{}", state);

    let script = r#"
const leaf = getLayerByName('l39');
renderSystemGraph(leaf, {});
console.log('chain', getChainIds('l39').length);
for (const e of GRAPH_SIM.edges) console.log('edge', e.from, e.to);
ACTIVE_FLOW_ITEM = 'act:Vendor.F';
const flow = {};
renderFlowDiagram(leaf, flow);
console.log('flow', flow.innerHTML.includes('>on Timeout(&quot;&quot;)<'), flow.innerHTML.includes('>on Timeout<'));
"#;
    let Some(printed) = run_ui_script(&state, script) else { return };
    assert!(printed.contains("chain 40\n"), "{}", printed);
    assert!(printed.contains("edge act:Pay.Caller act:Vendor.F\n"), "{}", printed);
    assert!(!printed.contains("edge act:Pay.Caller act:F\n"), "{}", printed);
    assert!(printed.contains("flow true true\n"), "{}", printed);

    let refined = "layer base\ngroup InternalSystem\nsystem Pay in InternalSystem\nsystem Vendor\n\
                   resource A { states { X } initial X }\n\
                   action Vendor.F(a: A) { on NotFound on ResourceUnavailable on Timeout on Ok { call Pay.G(a) } }\n\
                   action Pay.G(a: A) { on NotFound on ResourceUnavailable on Timeout on Ok { call F(a) } }\n\
                   layer leaf refines base\nrefine action Pay.G { on Ok { } }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(refined));
    assert_eq!(status, 200, "{}", state);
    let script = r#"
for (const view of ['base', 'leaf']) {
  renderSystemGraph(getLayerByName(view), {});
  for (const e of GRAPH_SIM.edges) console.log(view, 'edge', e.from, e.to);
}
"#;
    let Some(printed) = run_ui_script(&state, script) else { return };
    assert!(printed.contains("base edge act:Pay.G act:Vendor.F\n"), "{}", printed);
    assert!(!printed.contains("leaf edge act:Pay.G act:Vendor.F\n"), "{}", printed);
    assert!(printed.contains("leaf edge act:Vendor.F act:Pay.G\n"), "{}", printed);
}

/// Inline handlers (`onclick="..."`) of the studio may only interpolate row ids and numbers:
/// HTML entities are decoded before the handler's JS runs, so `esc(name)` inside one does not
/// stop a name from breaking out of its string literal. Names go through `data-*` attributes
/// and the delegated click handler instead (the Delete buttons of actions and events did not).
#[test]
fn studio_inline_handlers_interpolate_no_names() {
    let html = include_str!("../src/ui.html");
    // Locals that hold numbers computed by the studio itself.
    const NUMERIC_LOCALS: [&str; 2] = ["canvasW", "canvasH"];
    let mut offenders = Vec::new();
    for attribute in html.split("onclick=\"").skip(1) {
        let handler = &attribute[..attribute.find('"').unwrap_or(attribute.len())];
        for interpolation in handler.split("${").skip(1) {
            let expr = interpolation.split('}').next().unwrap_or("").trim();
            let is_id = expr.split_once('.').is_some_and(|(row, field)| field == "id" && row.chars().all(|c| c.is_ascii_alphanumeric()));
            if !is_id && !NUMERIC_LOCALS.contains(&expr) {
                offenders.push(handler.to_string());
            }
        }
    }
    // The comment that states the rule quotes a bad example.
    offenders.retain(|handler| !handler.starts_with("...'"));
    assert!(offenders.is_empty(), "inline handlers interpolating non-ids: {:#?}", offenders);
    assert!(html.contains("case 'delete-declaration': deleteDeclaration(d.path, d.what)"));
}

/// A reference is not re-resolved when its target is deleted: `Pay.G`'s `call F` means
/// `Pay.F`, so deleting `Pay.F` is refused even though `Vendor.F` would answer `F` afterwards;
/// allowing it would silently redirect the call to another action.
#[test]
fn deletes_never_redirect_references_to_another_declaration() {
    let server = Server::start();
    let source = "layer base\nsystem Vendor\nsystem Pay\nresource A { states { X } initial X }\n\
                  action Vendor.F(a: A) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
                  action Pay.F(a: A) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
                  action Pay.G(a: A) { on NotFound on ResourceUnavailable on Timeout on Ok { call F(a) } }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", state);
    let pay_f = ids_named(&state, "actions", "Pay.F")[0];
    let (status, body) = server.send_json("DELETE", &format!("/api/actions/{}", pay_f), "{}");
    assert_eq!(status, 409, "{}", body);
    assert!(body.contains("action 'Pay.F' is still referenced") && body.contains("call in action Pay.G"), "{}", body);
}

#[test]
fn state_exposes_and_updates_action_and_event_metadata() {
    let server = Server::start();
    let source = "layer base\nsystem Pay\nresource R { states { A } initial A v: int }\n\
                  action Pay.Send(r: R) serialized(\"pay-lock\") best_effort timeout 250ms http POST \"/v1/send\" {\n\
                      on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
                      on Ok\n\
                  }\n\
                  event Pay.Tick(r: R) serialized { on A }\n\
                  layer leaf refines base\n\
                  refine action Pay.Send { on Ok }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", state);

    let send_obj = object_named(&state, "actions", "Pay.Send");
    assert!(send_obj.contains("\"distributed_lock\":\"pay-lock\""), "{}", send_obj);
    assert!(send_obj.contains("\"timeout_ms\":250"), "{}", send_obj);
    assert!(send_obj.contains("\"best_effort\":true"), "{}", send_obj);
    assert!(send_obj.contains("\"http_method\":\"POST\",\"http_path\":\"/v1/send\""), "{}", send_obj);

    let tick_obj = object_named(&state, "events", "Pay.Tick");
    assert!(tick_obj.contains("\"distributed_lock\":\"self:Pay.Tick\""), "{}", tick_obj);

    let [base_send, refine_send] = ids_named(&state, "actions", "Pay.Send")[..] else { panic!("{}", state) };

    // Updating HTTP route on the action works via both `/api/actions/<id>/http` and `/api/actions/<id>`.
    let (status, updated) = server.send_json(
        "PUT",
        &format!("/api/actions/{}/http", base_send),
        "{\"http_method\":\"put\",\"http_path\":\"/v2/send\"}",
    );
    assert_eq!(status, 200, "{}", updated);
    assert!(updated.contains("\"http_method\":\"PUT\",\"http_path\":\"/v2/send\""), "{}", updated);
    assert!(studio_spec(&updated).contains("http PUT \"/v2/send\""), "{}", updated);

    let (status, updated) = server.send_json(
        "PUT",
        &format!("/api/actions/{}", base_send),
        "{\"http_method\":\"DELETE\",\"http_path\":\"/v2/send/item\",\"timeout_ms\":500}",
    );
    assert_eq!(status, 200, "{}", updated);
    assert!(updated.contains("\"http_method\":\"DELETE\",\"http_path\":\"/v2/send/item\""), "{}", updated);
    assert!(updated.contains("\"timeout_ms\":500"), "{}", updated);

    // `refine action` can also attach/override an HTTP route in a child layer and clear it.
    let (r_status, r_updated) = server.send_json(
        "PUT",
        &format!("/api/actions/{}/http", refine_send),
        "{\"http_method\":\"GET\",\"http_path\":\"/v3/send\"}",
    );
    assert_eq!(r_status, 200, "{}", r_updated);
    assert!(studio_spec(&r_updated).contains("refine action Pay.Send"), "{}", studio_spec(&r_updated));
    assert!(studio_spec(&r_updated).contains("http GET \"/v3/send\""), "{}", studio_spec(&r_updated));
    assert_eq!(
        server.send_json("PUT", &format!("/api/actions/{}/http", refine_send), "{\"http_method\":null,\"http_path\":null}").0,
        200
    );

    // Invalid updates (partial route, bad method, bad path, missing id) are rejected cleanly.
    assert_eq!(
        server.send_json("PUT", &format!("/api/actions/{}/http", base_send), "{\"http_method\":\"GET\"}").0,
        400
    );
    assert_eq!(
        server.send_json("PUT", &format!("/api/actions/{}/http", base_send), "{\"http_method\":\"BOGUS\",\"http_path\":\"/x\"}").0,
        400
    );
    assert_eq!(
        server.send_json("PUT", &format!("/api/actions/{}/http", base_send), "{\"http_method\":\"GET\",\"http_path\":\"no-slash\"}").0,
        400
    );
    assert_eq!(
        server.send_json("PUT", "/api/actions/999999/http", "{\"http_method\":\"GET\",\"http_path\":\"/x\"}").0,
        404
    );

    // Clearing the HTTP route sets both back to null and removes `http ...` from rendered `.bspec`.
    let (status, cleared) = server.send_json(
        "PUT",
        &format!("/api/actions/{}/http", base_send),
        "{\"http_method\":null,\"http_path\":null}",
    );
    assert_eq!(status, 200, "{}", cleared);
    let cleared_send = object_named(&cleared, "actions", "Pay.Send");
    assert!(cleared_send.contains("\"http_method\":null,\"http_path\":null"), "{}", cleared_send);
    assert!(!studio_spec(&cleared).contains(" http "), "{}", studio_spec(&cleared));
}

#[test]
fn studio_flow_parser_loops_geometry_headers_and_domain_neutral_views() {
    let html = include_str!("../src/ui.html");
    assert!(html.contains(".modal-bg {") && html.contains(".modal-box {"), "missing #flowModal CSS rules");
    assert!(!html.contains("window.onmousemove ="), "must not clobber window.onmousemove on re-renders");

    let server = Server::start();
    let source = "layer base\n\
                  group Customer\n\
                  group Banned\n\
                  group CustomerVIP\n\
                  system Billing\n\
                  system Audit\n\
                  resource Seat {\n\
                      states { Open, Closed }\n\
                      initial Open\n\
                      k : key\n\
                      available_seats : int\n\
                      retryCount : int\n\
                      customer_id : int\n\
                      auth_token : int\n\
                      Customer : int\n\
                      index(k)\n\
                  }\n\
                  action Audit.Record(s: Seat) {\n\
                      on NotFound on ResourceUnavailable on Timeout on Ok\n\
                  }\n\
                  action Audit.Secondary(s: Seat) {\n\
                      on NotFound on ResourceUnavailable on Timeout on Ok\n\
                  }\n\
                  event Billing.Notified(s: Seat) calls Audit.Secondary {\n\
                      on Open calls Audit.Record spawns Billing.FollowUp {\n\
                          tx \"MarkOpen\" locks(s) { s.retryCount = s.retryCount + 1 }\n\
                      }\n\
                      on Closed\n\
                  }\n\
                  event Billing.FollowUp(s: Seat) {\n\
                      on Open\n\
                      on Closed\n\
                  }\n\
                  permission P_BATCH on Billing.ProcessBatch(actor, s, k) {\n\
                      actor in Customer and !(actor in Banned) and ((actor in CustomerVIP) -> false) and s.Customer == 0\n\
                  }\n\
                  action Billing.ProcessBatch(s: Seat, k: key) serialized(\"batch\") best_effort timeout 150ms http POST \"/v1/batch\" calls Audit.Record {\n\
                      on Unauthorized on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
                      on Ok spawns Billing.Notified {\n\
                          tx \"BatchLoop\" locks(s) {\n\
                              assume s.available_seats >= 0\n\
                              for row in query Seat by(k == k) {\n\
                                  row.retryCount = row.retryCount + 1\n\
                                  row.available_seats = row.available_seats - 1\n\
                                  row.customer_id = 42\n\
                                  row.auth_token = 7\n\
                              }\n\
                          }\n\
                      }\n\
                  }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", state);

    let script = r#"
const assert = (cond, msg) => { if (!cond) throw new Error(msg); };

// 1. Block comments, bspec string literals without backslash escapes, `for ... in query`, and multiline statements
const parsed = parseFlowStmts(`
  /* leading block comment with { } and "quotes" */
  tx "a\\" locks(s) {
    assume s.available_seats >= 0
      and s.retryCount >= 0
    let created = create Seat
    {
      customer_id: 1,
      /* inline comment */ auth_token: 2
    }
    for item in query Seat by(k == k) {
      item.retryCount = item.retryCount + 1
    }
  }
`);
assert(parsed.length === 1 && parsed[0].kind === 'tx', 'expected tx');
assert(parsed[0].label === 'a\\', 'bspec string literal must end at second quote: got ' + parsed[0].label);
assert(parsed[0].body.length === 3, 'expected assume, create, for inside tx: ' + JSON.stringify(parsed[0].body));
assert(parsed[0].body[0].kind === 'assume' && parsed[0].body[0].expr.includes('and s.retryCount >= 0'), 'multiline assume failed');
assert(parsed[0].body[1].kind === 'create' && parsed[0].body[1].fields.includes('auth_token: 2'), 'multiline create failed');
assert(parsed[0].body[2].kind === 'for' && parsed[0].body[2].varName === 'item' && parsed[0].body[2].resName === 'Seat' && parsed[0].body[2].filter === 'k == k', 'for-query parse failed');
assert(parsed[0].body[2].body.length === 1 && parsed[0].body[2].body[0].kind === 'assign', 'for-query body failed');

// 2. Domain-neutral Business View steps (no hardcoded Inventory / Restore, no dropped _id / token / available_seats)
const baseLayer = getLayerByName('base');
ACTIVE_FLOW_ITEM = 'act:Billing.ProcessBatch';
var FLOW_MODE = 'business';
const bizContainer = {};
renderFlowDiagram(baseLayer, bizContainer);
assert(bizContainer.innerHTML.includes('For each Seat'), 'Business View missing for-loop container');
assert(bizContainer.innerHTML.includes('LOOP'), 'Business View missing LOOP tag');
assert(bizContainer.innerHTML.includes('Increase Retry Count by 1'), 'missing generic Increase step');
assert(bizContainer.innerHTML.includes('Decrease Available Seats by 1'), 'missing generic Decrease step');
assert(!bizContainer.innerHTML.includes('INVENTORY') && !bizContainer.innerHTML.includes('Restore '), 'hardcoded Inventory/Restore leaked');
assert(bizContainer.innerHTML.includes('Customer Id'), '_id field was wrongly dropped');
assert(bizContainer.innerHTML.includes('Auth Token'), 'token field was wrongly dropped');
assert(bizContainer.innerHTML.includes('Require Available Seats'), 'available_seats assume was wrongly dropped');
// Action header `calls Audit.Record` and branch header `spawns Billing.Notified` alongside non-empty body_txt:
assert(bizContainer.innerHTML.includes('AUDIT') && bizContainer.innerHTML.includes('Record'), 'header calls_csv missing in action Business View');
assert(bizContainer.innerHTML.includes('Emit Notified'), 'header spawns_csv missing in action Business View');

// 3. Technical View: `for ... in query`, header calls/spawns, HTTP/modifier subtitle, and event header calls/spawns
FLOW_MODE = 'technical';
const techContainer = {};
renderFlowDiagram(baseLayer, techContainer);
assert(techContainer.innerHTML.includes('class="flow-for"'), 'Technical View missing flow-for loop container');
assert(techContainer.innerHTML.includes('for row in query Seat by(k == k)'), 'Technical View missing for-loop header');
assert(techContainer.innerHTML.includes('Audit.Record'), 'header calls_csv missing in action Technical View');
assert(techContainer.innerHTML.includes('Billing.Notified'), 'header spawns_csv missing in action Technical View');
assert(techContainer.innerHTML.includes('POST /v1/batch'), 'HTTP route missing in Technical View subtitle');

ACTIVE_FLOW_ITEM = 'ev:Billing.Notified';
const evTechContainer = {};
renderFlowDiagram(baseLayer, evTechContainer);
assert(evTechContainer.innerHTML.includes('Audit.Record'), 'handler header calls_csv missing when body_txt non-empty');
assert(evTechContainer.innerHTML.includes('Audit.Secondary'), 'event header calls_csv missing when body_txt non-empty');
assert(evTechContainer.innerHTML.includes('Billing.FollowUp'), 'handler header spawns_csv missing when body_txt non-empty');

// 4. Asymmetric `if/else` bounding-box alignment in `drawBizSeq`
const asymStmts = parseFlowStmts(`
  if x == 1 {
    s.retryCount = 2
  } else {
    if y == 2 {
      call Audit.Record(s)
    } else {
      let other = create Seat { customer_id: 99 }
    }
  }
`);
const bizAsym = toBusinessSteps(asymStmts);
const seq = measureBizSeq(bizAsym);
const cx = 600;
const parts = [];
drawBizSeq(seq, cx, 40, parts);
const svg = parts.join('\n');
const minAllowed = cx - seq.w / 2 - 0.5;
const maxAllowed = cx + seq.w / 2 + 0.5;
for (const m of svg.matchAll(/<rect x="([0-9.\-]+)" y="[0-9.\-]+" width="([0-9.\-]+)"/g)) {
  const rx = Number(m[1]), rw = Number(m[2]);
  assert(rx >= minAllowed && rx + rw <= maxAllowed, `rect [${rx}, ${rx + rw}] protrudes outside [${minAllowed}, ${maxAllowed}]`);
}
for (const m of svg.matchAll(/<polygon points="([^"]+)"/g)) {
  for (const pt of m[1].trim().split(/\s+/)) {
    const px = Number(pt.split(',')[0]);
    assert(px >= minAllowed && px <= maxAllowed, `polygon point x=${px} protrudes outside [${minAllowed}, ${maxAllowed}]`);
  }
}

// 5. System Graph permission edges ignore negated/field/implication-antecedent group mentions
renderSystemGraph(baseLayer, {});
const permEdges = GRAPH_SIM.edges.filter(e => e.perms > 0).map(e => `${e.from}->${e.to}`);
assert(permEdges.includes('grp:Customer->act:Billing.ProcessBatch'), 'Customer should be permitted: ' + JSON.stringify(permEdges));
assert(!permEdges.some(e => e.startsWith('grp:Banned->')), 'negated Banned group must not get permitted arrow: ' + JSON.stringify(permEdges));
assert(!permEdges.some(e => e.startsWith('grp:CustomerVIP->')), '(actor in CustomerVIP) -> false must not get permitted arrow: ' + JSON.stringify(permEdges));

// 6. Action cards display HTTP route + modifiers, and promptNewLayer only switches ACTIVE_LAYER on success
const els = new Map();
globalThis.document = {
  getElementById: id => {
    if (!els.has(id)) els.set(id, { innerHTML: '', textContent: '', classList: { add() {}, remove() {} } });
    return els.get(id);
  },
  addEventListener: () => {},
};
var ACTIVE_LAYER = 'base', VIEW_MODE = 'owned';
globalThis.renderVerifyPanel = () => {};
(0, eval)(grab('function render()', 'function canonicalMemberName').replace(/^const /gm, 'var '));
render();
const cardsHtml = els.get('content').innerHTML;
assert(cardsHtml.includes('POST /v1/batch'), 'action card missing HTTP route badge');
assert(cardsHtml.includes('serialized("batch")'), 'action card missing serialized badge: ' + cardsHtml);
assert(cardsHtml.includes('timeout 150ms'), 'action card missing timeout badge');
assert(cardsHtml.includes('best_effort'), 'action card missing best_effort badge');

(0, eval)(grab('async function promptNewLayer()', 'function addRule').replace(/^const /gm, 'var '));
let prompts = ['bad name', 'base'];
globalThis.prompt = () => prompts.shift();
globalThis.api = async () => false;
globalThis.selectLayer = name => { ACTIVE_LAYER = name; };
(async () => {
  await promptNewLayer();
  assert(ACTIVE_LAYER === 'base', 'ACTIVE_LAYER switched despite failed POST /api/layers: ' + ACTIVE_LAYER);
  prompts = ['qa_layer', 'base'];
  globalThis.api = async () => true;
  await promptNewLayer();
  assert(ACTIVE_LAYER === 'qa_layer', 'ACTIVE_LAYER did not switch after successful POST /api/layers: ' + ACTIVE_LAYER);
  console.log('ui-checks-ok');
})();
"#;
    let Some(printed) = run_ui_script(&state, script) else { return };
    assert!(printed.contains("ui-checks-ok\n"), "{}", printed);
}

#[test]
fn import_preserves_reordered_refine_resource_state_maps() {
    let server = Server::start();
    let source = "layer base\n\
                  resource Account { states { Active, Inactive } initial Active }\n\
                  layer child refines base\n\
                  refine resource Account {\n\
                      states { Frozen, Closed }\n\
                      map Closed -> Inactive\n\
                      map Frozen -> Active\n\
                  }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", state);
    let rendered = studio_spec(&state);
    let states_pos = rendered.find("states { Frozen, Closed }").expect("added states order preserved");
    let closed_pos = rendered.find("map Closed -> Inactive").expect("Closed map preserved");
    let frozen_pos = rendered.find("map Frozen -> Active").expect("Frozen map preserved");
    assert!(states_pos < closed_pos && closed_pos < frozen_pos, "{}", rendered);
}

#[test]
fn http_routes_idempotency_and_locks_are_semantically_validated() {
    let server = Server::start();
    let source = "layer base\n\
                  resource R { states { A } initial A }\n\
                  system Pay\n\
                  action Send(r: R, req_id: key, flag: bool) {\n\
                      on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
                      on Ok\n\
                  }\n\
                  action Cancel(r: R, cancel_id: key) {\n\
                      on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
                      on Ok\n\
                  }\n\
                  event Tick(r: R, req_id: key) { on A }\n\
                  system Audit\n\
                  action Audit.Send(r: R, req_id: key) {\n\
                      on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
                      on Ok\n\
                  }\n\
                  layer leaf refines base\n\
                  refine action Pay.Send { on Ok }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", state);

    // Note: in `base`, `Send` is declared unqualified under `system Pay` (`actions.name == "Send"`).
    let base_send = ids_named(&state, "actions", "Send")[0];
    let refine_send = ids_named(&state, "actions", "Pay.Send")[0];
    let cancel = id_named(&state, "actions", "Cancel");
    let audit_send = id_named(&state, "actions", "Audit.Send");
    let tick = id_named(&state, "events", "Tick");

    // 1. Malformed `{param}` syntax, unknown parameters, and `bool` parameters are rejected on both action & refine action.
    for bad_path in [
        "/v1/{unclosed",
        "/v1/stray}",
        "/v1/{nested{x}}",
        "/v1/{}",
        "/v1/{123}",
        "/v1/{layer}",
        "/v1/{req_id}/dup/{req_id}",
        "/v1/{unknown_param}",
        "/v1/{flag}",
    ] {
        let payload = format!("{{\"http_method\":\"POST\",\"http_path\":\"{}\"}}", bad_path);
        let (st1, b1) = server.send_json("PUT", &format!("/api/actions/{}/http", base_send), &payload);
        assert_eq!(st1, 400, "base accepted {:?}: {}", bad_path, b1);
        let (st2, b2) = server.send_json("PUT", &format!("/api/actions/{}/http", refine_send), &payload);
        assert_eq!(st2, 400, "refine accepted {:?}: {}", bad_path, b2);
        let (st3, b3) = server.send_json("PUT", &format!("/api/actions/{}", base_send), &payload);
        assert_eq!(st3, 400, "metadata PUT accepted {:?}: {}", bad_path, b3);
    }

    // 2. Valid `{req_id}` route succeeds, duplicate `(system, method, route_shape)` in `Pay` is rejected,
    //    while the same route shape in another system (`Audit`) succeeds.
    assert_eq!(
        server.send_json("PUT", &format!("/api/actions/{}/http", base_send), "{\"http_method\":\"POST\",\"http_path\":\"/v1/items/{req_id}\"}").0,
        200
    );
    let (dup_status, dup_body) = server.send_json(
        "PUT",
        &format!("/api/actions/{}/http", cancel),
        "{\"http_method\":\"POST\",\"http_path\":\"/v1/items/{cancel_id}\"}",
    );
    assert_eq!(dup_status, 400, "duplicate route shape accepted: {}", dup_body);
    assert!(dup_body.contains("duplicate HTTP route"), "{}", dup_body);
    assert_eq!(
        server.send_json("PUT", &format!("/api/actions/{}/http", audit_send), "{\"http_method\":\"POST\",\"http_path\":\"/v1/items/{req_id}\"}").0,
        200
    );
    // Child `refine action` overriding to a route already claimed by `Cancel` in `base` is also rejected.
    assert_eq!(
        server.send_json("PUT", &format!("/api/actions/{}/http", cancel), "{\"http_method\":\"DELETE\",\"http_path\":\"/v1/items/{cancel_id}\"}").0,
        200
    );
    assert_eq!(
        server.send_json("PUT", &format!("/api/actions/{}/http", refine_send), "{\"http_method\":\"DELETE\",\"http_path\":\"/v1/items/{req_id}\"}").0,
        400
    );

    // 3. Setting `idempotent: false` clears `idempotency_key` to `""` on both actions and events.
    assert_eq!(
        server.send_json("PUT", &format!("/api/actions/{}/idempotent", base_send), "{\"idempotent\":true,\"idempotency_key\":\"req_id\"}").0,
        200
    );
    let (status, off_act) = server.send_json(
        "PUT",
        &format!("/api/actions/{}/idempotent", base_send),
        "{\"idempotent\":false,\"idempotency_key\":\"req_id\"}",
    );
    assert_eq!(status, 200, "{}", off_act);
    assert!(object_named(&off_act, "actions", "Send").contains("\"idempotent\":false,\"idempotency_key\":\"\""), "{}", off_act);

    assert_eq!(
        server.send_json("PUT", &format!("/api/events/{}/idempotent", tick), "{\"idempotent\":true,\"idempotency_key\":\"req_id\"}").0,
        200
    );
    let (status, off_ev) = server.send_json(
        "PUT",
        &format!("/api/events/{}/idempotent", tick),
        "{\"idempotent\":false,\"idempotency_key\":\"req_id\"}",
    );
    assert_eq!(status, 200, "{}", off_ev);
    assert!(object_named(&off_ev, "events", "Tick").contains("\"idempotent\":false,\"idempotency_key\":\"\""), "{}", off_ev);

    // 4. Bare `"serialized": true` on system-owned `Send` / `Tick` stores `"self:Send"` / `"self:Tick"`
    //    (rendering bare `serialized`), while explicit `"distributed_lock"` preserves the lock key verbatim.
    let (status, ser_act) = server.send_json("PUT", &format!("/api/actions/{}", base_send), "{\"serialized\":true,\"timeout_ms\":0}");
    assert_eq!(status, 200, "{}", ser_act);
    assert!(object_named(&ser_act, "actions", "Send").contains("\"distributed_lock\":\"self:Send\",\"timeout_ms\":0"), "{}", ser_act);
    assert!(studio_spec(&ser_act).contains("action Send(r: R, req_id: key, flag: bool) serialized timeout 0ms"), "{}", studio_spec(&ser_act));

    let (status, exp_act) = server.send_json("PUT", &format!("/api/actions/{}", base_send), "{\"distributed_lock\":\"explicit-key\"}");
    assert_eq!(status, 200, "{}", exp_act);
    assert!(studio_spec(&exp_act).contains("serialized(\"explicit-key\")"), "{}", studio_spec(&exp_act));

    assert_eq!(
        server.send_json("PUT", &format!("/api/actions/{}", base_send), "{\"serialized\":true,\"distributed_lock\":\"k\"}").0,
        400
    );

    let (status, ser_ev) = server.send_json("PUT", &format!("/api/events/{}", tick), "{\"serialized\":true}");
    assert_eq!(status, 200, "{}", ser_ev);
    assert!(object_named(&ser_ev, "events", "Tick").contains("\"distributed_lock\":\"self:Tick\""), "{}", ser_ev);
    assert!(studio_spec(&ser_ev).contains("event Tick(r: R, req_id: key) serialized {"), "{}", studio_spec(&ser_ev));

    let (status, clr_ev) = server.send_json("PUT", &format!("/api/events/{}", tick), "{\"serialized\":false}");
    assert_eq!(status, 200, "{}", clr_ev);
    assert!(object_named(&clr_ev, "events", "Tick").contains("\"distributed_lock\":null"), "{}", clr_ev);
    assert_eq!(server.send_json("PUT", "/api/events/999999", "{\"serialized\":true}").0, 404);
}

#[test]
fn excess_connections_receive_fast_503_without_stalling_accept_loop() {
    let server = Server::start();
    let mut held = Vec::new();
    for _ in 0..64 {
        let mut s = TcpStream::connect(("127.0.0.1", server.port)).expect("open slot");
        s.write_all(b"GET /api/state HTTP/1.1\r\n").unwrap();
        held.push(s);
    }
    // Give the accept thread a brief moment to register all 64 slots.
    std::thread::sleep(Duration::from_millis(50));

    let started = std::time::Instant::now();
    let (status, body) = server.get_state();
    assert_eq!(status, 503, "{}", body);
    assert!(body.contains("too many open connections"), "{}", body);
    assert!(started.elapsed() < Duration::from_millis(500), "503 took {:?}", started.elapsed());

    drop(held);
    // Once the idle sockets close, connection slots are returned and normal requests succeed.
    let deadline = std::time::Instant::now() + Duration::from_secs(5);
    loop {
        let (status, _) = server.get_state();
        if status == 200 {
            break;
        }
        assert!(std::time::Instant::now() < deadline, "slots did not recover");
        std::thread::sleep(Duration::from_millis(25));
    }
}

#[test]
fn studio_ui_guards_cycle_edges_flow_serialized_and_edit_controls() {
    let server = Server::start();
    let source = "layer base\n\
                  resource R { states { Open } initial Open }\n\
                  action Post(r: R) { on NotFound on ResourceUnavailable on Timeout on Ok { call Transfer(r) } }\n\
                  action Transfer(r: R) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
                  event Ping(r: R) { on Open { spawn Pong(r) } }\n\
                  event Pong(r: R) { on Open }\n\
                  system Pay\n\
                  system Audit\n\
                  action Pay.PostTransfer(r: R) serialized { on NotFound on ResourceUnavailable on Timeout on Ok { call Audit.TransferCheck(r) } }\n\
                  action Audit.TransferCheck(r: R) serialized(\"audit-lock\") timeout 90ms best_effort { on NotFound on ResourceUnavailable on Timeout on Ok { call Pay.PostTransfer(r) } }\n\
                  event Pay.PingPong(r: R) serialized { on Open { spawn Audit.PongPing(r) } }\n\
                  event Audit.PongPing(r: R) { on Open { spawn Pay.PingPong(r) } }\n";
    let (status, state) = server.send_json("POST", "/api/import", &import_json(source));
    assert_eq!(status, 200, "{}", state);
    let verified_state = state_when_all_verified(&server, "/api/state?layer=base");

    let script = r#"
const assert = (cond, msg) => { if (!cond) throw new Error(msg); };
const els = new Map();
globalThis.document = {
  getElementById: id => {
    if (!els.has(id)) els.set(id, { innerHTML: '', textContent: '', classList: { add() {}, remove() {} } });
    return els.get(id);
  },
  addEventListener: () => {},
};
var ACTIVE_LAYER = 'base', VIEW_MODE = 'owned', FLOW_MODE = 'technical';
var SELECTED_NODE = null, SELECTED_EDGE = null, HOVERED_EDGE = null;
globalThis.renderVerifyPanel = () => {};
(0, eval)(grab('function render()', 'function canonicalMemberName').replace(/^const /gm, 'var '));
(0, eval)(grab('function updateGraphInspector()', 'function toggleGraphLabels').replace(/^const /gm, 'var '));
(0, eval)(grab('function editRule(', 'let FLOW_EDIT = null;').replace(/^const /gm, 'var '));

// 1. Null guards: missing row ids never throw TypeError across any edit helper.
let apiCalls = [];
globalThis.api = async (method, path, body) => { apiCalls.push({ method, path, body }); return true; };
globalThis.prompt = () => { throw new Error('prompt must not be called when item is missing'); };
for (const fn of [
  () => editRule(999999),
  () => editIdempotency('actions', 999999),
  () => editIdempotency('events', 999999),
  () => editSerialized('actions', 999999),
  () => editSerialized('events', 999999),
  () => editActionTimeout(999999),
  () => editActionBestEffort(999999),
  () => editActionReturnType(999999),
  () => editActionHttp(999999),
  () => editActionCalls(999999),
  () => editActionFaults(999999),
]) {
  fn();
}
assert(apiCalls.length === 0, 'missing row id must not call api');

// 2. Exact cycle-edge matching: substring lookalikes ("Post" -> "Transfer", "Ping" -> "Pong") stay non-error.
const baseLayer = getLayerByName('base');
renderSystemGraph(baseLayer, {});
const edgeErr = (from, to) => {
  const e = GRAPH_SIM.edges.find(x => x.from === from && x.to === to);
  assert(e, `missing edge ${from} -> ${to}`);
  return e.error;
};
assert(edgeErr('act:Pay.PostTransfer', 'act:Audit.TransferCheck') === true, 'real action cycle hop 1 should be red');
assert(edgeErr('act:Audit.TransferCheck', 'act:Pay.PostTransfer') === true, 'real action cycle hop 2 should be red');
assert(edgeErr('act:Post', 'act:Transfer') === false, 'unrelated Post -> Transfer falsely marked as cycle error');
assert(edgeErr('ev:Pay.PingPong', 'ev:Audit.PongPing') === true, 'real event cycle hop 1 should be red');
assert(edgeErr('ev:Audit.PongPing', 'ev:Pay.PingPong') === true, 'real event cycle hop 2 should be red');
assert(edgeErr('ev:Ping', 'ev:Pong') === false, 'unrelated Ping -> Pong falsely marked as cycle error');

// 3. updateGraphInspector falls back to edge endpoint id if node is absent from GRAPH_SIM.nodes.
GRAPH_SIM.edges.push({ id: 'act:Post-->act:Ghost', from: 'act:Post', to: 'act:Ghost', items: [{ label: 'calls' }], label: 'calls' });
SELECTED_NODE = 'act:Post';
updateGraphInspector();
const inspHtml = els.get('graphInspector').innerHTML;
assert(inspHtml.includes('act:Ghost') && !inspHtml.includes('undefined'), 'missing node title leaked undefined: ' + inspHtml);

// 4. Flow diagram Technical View entrySub displays both bare `serialized` and `serialized("...")`.
ACTIVE_FLOW_ITEM = 'act:Pay.PostTransfer';
const flowBare = {};
renderFlowDiagram(baseLayer, flowBare);
assert(flowBare.innerHTML.includes('Pay · serialized<') || flowBare.innerHTML.includes('Pay · serialized '), 'bare serialized missing in action flow subtitle: ' + flowBare.innerHTML);
assert(!flowBare.innerHTML.includes('self:'), 'raw self: lock leaked into flow subtitle: ' + flowBare.innerHTML);

ACTIVE_FLOW_ITEM = 'act:Audit.TransferCheck';
const flowNamed = {};
renderFlowDiagram(baseLayer, flowNamed);
assert(flowNamed.innerHTML.includes('serialized(&quot;audit-lock&quot;)'), 'named serialized lock missing in flow subtitle: ' + flowNamed.innerHTML);

ACTIVE_FLOW_ITEM = 'ev:Pay.PingPong';
const flowEv = {};
renderFlowDiagram(baseLayer, flowEv);
assert(flowEv.innerHTML.includes('Pay · serialized'), 'bare serialized missing in event flow subtitle: ' + flowEv.innerHTML);

// 5. Card edit controls render and send expected PUT requests for serialized, timeout_ms, and best_effort.
render();
const cards = els.get('content').innerHTML;
assert(cards.includes('Serialized</button>') && cards.includes('Timeout</button>') && cards.includes('Best-Effort</button>'), 'missing new edit buttons on cards');

const postTransferRow = STATE.actions.find(a => a.name === 'Pay.PostTransfer');
const pingPongRow = STATE.events.find(e => e.name === 'Pay.PingPong');
globalThis.prompt = () => 'self';
editSerialized('events', pingPongRow.id);
globalThis.prompt = () => 'shared-lock';
editSerialized('actions', postTransferRow.id);
globalThis.prompt = () => '350ms';
editActionTimeout(postTransferRow.id);
editActionBestEffort(postTransferRow.id);

assert(apiCalls.length === 4, 'expected 4 api calls, got ' + JSON.stringify(apiCalls));
assert(apiCalls[0].path === `/api/events/${pingPongRow.id}` && apiCalls[0].body.serialized === true, 'event bare serialized call mismatch');
assert(apiCalls[1].path === `/api/actions/${postTransferRow.id}` && apiCalls[1].body.distributed_lock === 'shared-lock', 'action named lock call mismatch');
assert(apiCalls[2].path === `/api/actions/${postTransferRow.id}` && apiCalls[2].body.timeout_ms === 350, 'action timeout call mismatch');
assert(apiCalls[3].path === `/api/actions/${postTransferRow.id}` && apiCalls[3].body.best_effort === true, 'action best_effort toggle mismatch');
console.log('hardening-ui-ok');
"#;
    let Some(printed) = run_ui_script(&verified_state, script) else { return };
    assert!(printed.contains("hardening-ui-ok\n"), "{}", printed);
}

#[test]
fn standalone_resource_state_maps_and_refine_action_http_clear_are_validated_and_clean() {
    let server = Server::start();
    let exec_sqlite = |sql: &str| {
        let path_c = std::ffi::CString::new(server.db_path.to_str().unwrap()).unwrap();
        let sql_c = std::ffi::CString::new(sql).unwrap();
        let mut handle = std::ptr::null_mut();
        // SAFETY: valid C strings; handle closed before returning.
        unsafe {
            assert_eq!(sqlite3_open(path_c.as_ptr(), &mut handle), 0);
            let rc = sqlite3_exec(handle, sql_c.as_ptr(), 0, 0, 0);
            sqlite3_close(handle);
            assert_eq!(rc, 0, "sqlite3_exec failed for: {}", sql);
        }
    };

    // 1. Standalone `is_state = 0` map visibility in GET /api/state + UI pill rendering + PUT clear deletion.
    let valid_base = "layer base\n\
                      resource R { states { Open, Closed } initial Open }\n\
                      layer leaf refines base\n\
                      refine resource R {\n\
                          states { Hold }\n\
                          map Hold -> Open\n\
                      }\n";
    assert_eq!(server.send_json("POST", "/api/import", &import_json(valid_base)).0, 200);
    exec_sqlite(
        "INSERT INTO resource_states (resource_id, name, mapped_to, is_state) \
         SELECT id, 'SubOpen', 'Open', 0 FROM resources WHERE is_refinement = 1;",
    );
    let (status, state) = server.get_state();
    assert_eq!(status, 200, "{}", state);
    assert!(
        state.contains("\"name\":\"SubOpen\",\"mapped_to\":\"Open\",\"is_state\":false"),
        "GET /api/state must expose standalone is_state=0 map rows: {}",
        state
    );

    if let Some(printed) = run_ui_script(
        &state,
        r#"
const els = new Map();
globalThis.document = {
  getElementById: id => {
    if (!els.has(id)) els.set(id, { innerHTML: '', textContent: '', classList: { add() {}, remove() {} } });
    return els.get(id);
  },
  addEventListener: () => {},
};
var ACTIVE_LAYER = 'leaf', VIEW_MODE = 'owned', FLOW_MODE = 'technical';
var SELECTED_NODE = null, SELECTED_EDGE = null, HOVERED_EDGE = null;
globalThis.renderVerifyPanel = () => {};
(0, eval)(grab('function render()', 'function canonicalMemberName').replace(/^const /gm, 'var '));
render();
const cardsHtml = els.get('content').innerHTML;
if (!cardsHtml.includes('map SubOpen -&gt; Open')) throw new Error('missing standalone map pill: ' + cardsHtml);
console.log('standalone-map-ui-ok');
"#,
    ) {
        assert!(printed.contains("standalone-map-ui-ok\n"), "{}", printed);
    }

    let standalone_id: i64 = state
        .split("{\"id\":")
        .find(|chunk| chunk.starts_with(|c: char| c.is_ascii_digit()) && chunk.contains("\"name\":\"SubOpen\",\"mapped_to\":\"Open\",\"is_state\":false"))
        .expect("find SubOpen state object")
        .split(',')
        .next()
        .unwrap()
        .parse()
        .unwrap();

    // Clearing `mapped_to` to `""` on an `is_state = 0` row deletes that row cleanly (healing the spec!).
    let (put_st, after_clear) = server.send_json(
        "PUT",
        &format!("/api/resource_states/{}", standalone_id),
        "{\"name\":\"SubOpen\",\"mapped_to\":\"\"}",
    );
    assert_eq!(put_st, 200, "{}", after_clear);
    assert!(
        !after_clear.contains("\"is_state\":false") && !after_clear.contains("SubOpen"),
        "clearing mapped_to on standalone map row must delete it: {}",
        after_clear
    );

    // 2. Promoting an `is_state = 0` row via `POST /api/resource_states` (keeping existing `mapped_to`
    //    without inserting a duplicate `map`) + deleting `is_state = 1` cleans up duplicate `is_state = 0`.
    exec_sqlite(
        "INSERT INTO resource_states (resource_id, name, mapped_to, is_state) \
         SELECT id, 'Frozen', 'Closed', 0 FROM resources WHERE is_refinement = 1;",
    );
    let (_, promo_state) = server.get_state();
    let leaf_res_id: i64 = promo_state
        .split("\"resources\":[")
        .nth(1)
        .unwrap()
        .split("{\"id\":")
        .find(|chunk| chunk.contains("\"is_refinement\":true"))
        .expect("find leaf refine resource R")
        .split(',')
        .next()
        .unwrap()
        .parse()
        .unwrap();
    let (post_st, promoted) = server.send_json(
        "POST",
        "/api/resource_states",
        &format!("{{\"resource_id\":{},\"name\":\"Frozen\",\"mapped_to\":\"\"}}", leaf_res_id),
    );
    assert_eq!(post_st, 200, "{}", promoted);
    assert!(
        promoted.contains("\"name\":\"Frozen\",\"mapped_to\":\"Closed\",\"is_state\":true")
            && !promoted.contains("\"is_state\":false"),
        "POST must promote existing is_state=0 row while keeping mapped_to: {}",
        promoted
    );
    assert_eq!(
        studio_spec(&promoted).matches("map Frozen -> Closed").count(),
        1,
        "must not emit duplicate map:\n{}",
        studio_spec(&promoted)
    );

    // Seed a duplicate `is_state = 0` row for `Frozen` and verify `DELETE` on the `is_state = 1` row cleans up both!
    let frozen_id: i64 = promoted
        .split("{\"id\":")
        .find(|chunk| chunk.starts_with(|c: char| c.is_ascii_digit()) && chunk.contains("\"name\":\"Frozen\",\"mapped_to\":\"Closed\",\"is_state\":true"))
        .expect("find promoted Frozen id")
        .split(',')
        .next()
        .unwrap()
        .parse()
        .unwrap();
    exec_sqlite(
        "INSERT INTO resource_states (resource_id, name, mapped_to, is_state) \
         SELECT id, 'Frozen', 'Open', 0 FROM resources WHERE is_refinement = 1;",
    );
    let (del_st, after_del) = server.send_json("DELETE", &format!("/api/resource_states/{}", frozen_id), "{}");
    assert_eq!(del_st, 200, "{}", after_del);
    assert!(
        !after_del.contains("Frozen"),
        "DELETE on is_state=1 row must also delete orphan is_state=0 rows: {}",
        after_del
    );

    // 3. Clearing `refine action` HTTP override when it uncovers a parent route colliding in child layer MUST fail (400),
    //    and `{unknown_param}` / `{flag}` (`bool`) on `refine action` is rejected even when `resolve_layers` fails!
    let route_source = "layer base\n\
                        resource R { states { A } initial A }\n\
                        system Pay\n\
                        action Send(r: R, req_id: key, flag: bool) http POST \"/v1/items/{req_id}\" {\n\
                            on NotFound on ResourceUnavailable on Timeout on Ok\n\
                        }\n\
                        layer leaf refines base\n\
                        refine action Pay.Send http POST \"/v2/send/{req_id}\" { on Ok }\n\
                        action Pay.CreateItem(r: R, item_id: key) http POST \"/v1/items/{item_id}\" {\n\
                            on NotFound on ResourceUnavailable on Timeout on Ok\n\
                        }\n";
    let (st, rstate) = server.send_json("POST", "/api/import", &import_json(route_source));
    assert_eq!(st, 200, "{}", rstate);
    let refine_send_id = ids_named(&rstate, "actions", "Pay.Send")[0];
    let (clr_st, clr_body) = server.send_json(
        "PUT",
        &format!("/api/actions/{}/http", refine_send_id),
        "{\"http_method\":null,\"http_path\":null}",
    );
    assert_eq!(clr_st, 400, "clearing refine action HTTP override must catch uncovered parent route collision: {}", clr_body);
    assert!(clr_body.contains("duplicate HTTP route"), "{}", clr_body);

    exec_sqlite(
        "INSERT INTO actions (layer_id, system_name, name, is_refinement) \
         SELECT id, '', 'Ghost', 1 FROM layers WHERE name = 'leaf';",
    );
    for bad_path in ["/v1/{unknown_param}", "/v1/{flag}"] {
        let payload = format!("{{\"http_method\":\"POST\",\"http_path\":\"{}\"}}", bad_path);
        let (bad_st, bad_body) = server.send_json("PUT", &format!("/api/actions/{}/http", refine_send_id), &payload);
        assert_eq!(bad_st, 400, "accepted {} on unresolved view: {}", bad_path, bad_body);
    }
}
