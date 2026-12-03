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
