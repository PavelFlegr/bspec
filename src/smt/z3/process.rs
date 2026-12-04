//! The z3 process a thread's queries go to.
//!
//! Each thread keeps one `z3 -in` process for its lifetime: starting z3 costs milliseconds,
//! a query on a warm process tens of microseconds. Its replies are read by a helper thread
//! into a channel, so the querying thread can wait with a timeout and keep polling
//! `cancellation::should_stop` (z3's own `:timeout` does not know about a job's cancel flag).
//! A query that is cancelled, overruns, or gets a reply it does not understand kills the
//! process; the next query starts a fresh one, so no stale output can be misread.

use std::cell::RefCell;
use std::io::{BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

use super::smtlib::SESSION_SETUP;
use crate::smt::cancellation;

/// z3's answer to `(check-sat)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reply {
    Sat,
    Unsat,
    Unknown,
}

/// Why a query got no answer (it is then `Unknown`).
#[derive(Debug)]
pub enum Failure {
    /// The job's deadline passed or it was cancelled.
    Cancelled,
    /// z3 overran its own timeout by more than `OVERRUN_GRACE`.
    Overran,
    /// z3 could not be started, exited, or replied something unexpected.
    Broken(String),
}

/// See `Z3Process::run_query`. Measured on the queries of fuzzed specs: from about 50 KB the
/// one-off solver is faster, and below it the reset costs more than it saves.
const ISOLATE_QUERY_BYTES: usize = 64 * 1024;

/// How often a waiting query looks at the job's deadline and cancel flag.
const CANCEL_POLL: Duration = Duration::from_millis(5);

/// How long past its `:timeout` z3 may take to answer before it is killed (it checks the
/// timeout only now and then, e.g. not inside some preprocessing steps).
const OVERRUN_GRACE: Duration = Duration::from_secs(2);

/// Largest reply `read_reply` will buffer before killing a runaway z3 session.
const MAX_REPLY_BYTES: usize = 64 * 1024 * 1024;

/// Size of each raw stdout read in the reader thread, bounding queued pipe memory even when a
/// child emits a continuous stream without newlines.
const READ_CHUNK_BYTES: usize = 8 * 1024;

thread_local! {
    static SESSION: RefCell<Option<Z3Process>> = const { RefCell::new(None) };
}

/// Drops this thread's warm `z3` child process, if one is running.
pub fn reset_current_thread() {
    SESSION.with(|s| {
        if s.borrow().is_some() {
            let _ = s.borrow_mut().take();
        }
    });
}

#[cfg(test)]
pub(super) fn has_session_on_current_thread() -> bool {
    SESSION.with(|s| s.borrow().is_some())
}

pub struct Z3Process {
    binary: PathBuf,
    child: Child,
    stdin: BufWriter<ChildStdin>,
    /// Bounded byte chunks z3 printed on stdout, read by a helper thread.
    chunks: Receiver<Vec<u8>>,
    /// Unconsumed stdout bytes buffered after the last newline.
    pending: Vec<u8>,
    /// The `:timeout` last set (setting it costs about as much as a small query).
    timeout_ms: Option<u64>,
}

impl Z3Process {
    /// Runs `query` on this thread's z3 process for `binary`, starting one if needed. A
    /// failed query kills the process.
    pub fn with_session<T>(binary: &Path, query: impl FnOnce(&mut Z3Process) -> Result<T, Failure>) -> Result<T, Failure> {
        let mut process = match SESSION.with(|s| s.borrow_mut().take()) {
            Some(p) if p.binary == binary => p,
            _ => Self::start(binary).map_err(|e| report(Failure::Broken(format!("cannot start {}: {}", binary.display(), e))))?,
        };
        let result = query(&mut process);
        if result.is_ok() {
            SESSION.with(|s| *s.borrow_mut() = Some(process));
        }
        // On failure `process` drops here, which kills it.
        result.map_err(report)
    }

    fn start(binary: &Path) -> std::io::Result<Self> {
        let mut child = Command::new(binary)
            .args(["-in", "-smt2"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let mut stdout = child.stdout.take().expect("piped stdout");
        let (sender, chunks) = mpsc::sync_channel(256);
        std::thread::spawn(move || {
            let mut buf = [0u8; READ_CHUNK_BYTES];
            loop {
                match stdout.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        if sender.send(buf[..n].to_vec()).is_err() {
                            break;
                        }
                    }
                }
            }
        });
        let stdin = BufWriter::new(child.stdin.take().expect("piped stdin"));
        let mut process = Self {
            binary: binary.to_path_buf(),
            child,
            stdin,
            chunks,
            pending: Vec::new(),
            timeout_ms: None,
        };
        process.send(SESSION_SETUP).map_err(|e| std::io::Error::other(format!("{e:?}")))?;
        Ok(process)
    }

    pub fn send(&mut self, commands: &str) -> Result<(), Failure> {
        let written = self.stdin.write_all(commands.as_bytes()).and_then(|()| self.stdin.flush());
        written.map_err(|e| Failure::Broken(format!("writing to z3: {}", e)))
    }

    /// Runs one query (`body`) in a fresh scope with z3's time limit `timeout_ms`, leaving
    /// nothing of it behind.
    ///
    /// Queries normally run between `(push 1)` and `(pop 1)`, which costs nearly nothing. But
    /// after a push z3 solves with its incremental core, skipping the preprocessing it does
    /// for a one-off problem, and on large queries that is several times slower (a 1.6 MB
    /// query: 8 s vs 2 s). So a query whose text is at least `ISOLATE_QUERY_BYTES` long runs
    /// alone between two `(reset)`s instead, which costs a few milliseconds.
    pub fn run_query<T>(&mut self, script_len: usize, timeout_ms: u64, body: impl FnOnce(&mut Self) -> Result<T, Failure>) -> Result<T, Failure> {
        let isolated = script_len >= ISOLATE_QUERY_BYTES;
        if isolated {
            self.reset()?;
        }
        self.set_timeout(timeout_ms)?;
        if !isolated {
            self.send("(push 1)\n")?;
        }
        let result = body(self)?;
        if isolated {
            self.reset()?;
        } else {
            self.send("(pop 1)\n")?;
        }
        Ok(result)
    }

    /// Clears everything, options included, and sets the session up again.
    fn reset(&mut self) -> Result<(), Failure> {
        self.timeout_ms = None;
        self.send(&format!("(reset)\n{}", SESSION_SETUP))
    }

    /// Sets z3's per-query time limit, unless it already is `timeout_ms`.
    fn set_timeout(&mut self, timeout_ms: u64) -> Result<(), Failure> {
        if self.timeout_ms != Some(timeout_ms) {
            self.send(&format!("(set-option :timeout {})\n", timeout_ms))?;
            self.timeout_ms = Some(timeout_ms);
        }
        Ok(())
    }

    /// Reads the reply to `(check-sat)`, which z3 should give within `timeout_ms`. An error
    /// reply (about a declaration or assertion of the query) is a failure.
    pub fn read_verdict(&mut self, timeout_ms: u64) -> Result<Reply, Failure> {
        match self.read_reply(timeout_ms)?.as_str() {
            "sat" => Ok(Reply::Sat),
            "unsat" => Ok(Reply::Unsat),
            "unknown" => Ok(Reply::Unknown),
            other => Err(Failure::Broken(format!("unexpected reply to check-sat: {}", other))),
        }
    }

    /// Reads one complete reply (an atom, or lines until the parentheses balance), which z3
    /// should give within `timeout_ms`.
    pub fn read_reply(&mut self, timeout_ms: u64) -> Result<String, Failure> {
        self.read_reply_bounded(timeout_ms, MAX_REPLY_BYTES)
    }

    pub(super) fn read_reply_bounded(&mut self, timeout_ms: u64, max_bytes: usize) -> Result<String, Failure> {
        let wait = Duration::from_millis(timeout_ms).saturating_add(OVERRUN_GRACE);
        let give_up_at = Instant::now().checked_add(wait);
        let mut reply = String::new();
        let mut depth = 0i64;
        let mut lex = LexState::Normal;
        loop {
            let budget = max_bytes.saturating_sub(reply.len());
            let line = self.read_line_bounded(give_up_at, budget)?;
            depth += paren_balance_with_state(&line, &mut lex);
            let trimmed = line.trim();
            if reply.len().saturating_add(trimmed.len()).saturating_add(usize::from(!reply.is_empty())) > max_bytes {
                return Err(Failure::Broken("z3 reply exceeded maximum size".to_string()));
            }
            if !reply.is_empty() {
                reply.push('\n');
            }
            reply.push_str(trimmed);
            if lex == LexState::Normal && depth <= 0 && !reply.is_empty() {
                return Ok(reply);
            }
        }
    }

    fn read_line_bounded(&mut self, give_up_at: Option<Instant>, max_line_bytes: usize) -> Result<String, Failure> {
        loop {
            if let Some(nl) = self.pending.iter().position(|&b| b == b'\n') {
                if nl > max_line_bytes {
                    return Err(Failure::Broken("z3 reply exceeded maximum size".to_string()));
                }
                let mut raw: Vec<u8> = self.pending.drain(..=nl).collect();
                if raw.last() == Some(&b'\n') {
                    raw.pop();
                }
                if raw.last() == Some(&b'\r') {
                    raw.pop();
                }
                return String::from_utf8(raw).map_err(|_| Failure::Broken("invalid UTF-8 from z3".to_string()));
            }
            if self.pending.len() > max_line_bytes {
                return Err(Failure::Broken("z3 reply exceeded maximum size".to_string()));
            }
            if cancellation::should_stop() {
                return Err(Failure::Cancelled);
            }
            if give_up_at.is_some_and(|deadline| Instant::now() >= deadline) {
                return Err(Failure::Overran);
            }
            match self.chunks.recv_timeout(CANCEL_POLL) {
                Ok(chunk) => {
                    let line_end = chunk.iter().position(|&b| b == b'\n').unwrap_or(chunk.len());
                    if self.pending.len().saturating_add(line_end) > max_line_bytes {
                        return Err(Failure::Broken("z3 reply exceeded maximum size".to_string()));
                    }
                    self.pending.extend_from_slice(&chunk);
                }
                Err(RecvTimeoutError::Timeout) => continue,
                Err(RecvTimeoutError::Disconnected) => {
                    if self.pending.is_empty() {
                        return Err(Failure::Broken("z3 exited".to_string()));
                    }
                    let mut raw = std::mem::take(&mut self.pending);
                    if raw.last() == Some(&b'\r') {
                        raw.pop();
                    }
                    return String::from_utf8(raw).map_err(|_| Failure::Broken("invalid UTF-8 from z3".to_string()));
                }
            }
        }
    }
}

impl Drop for Z3Process {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LexState {
    Normal,
    InString,
    InQuotedSymbol,
}

/// Opening minus closing parentheses outside SMT-LIB string literals (`"..."`), quoted symbols
/// (`|...|`), and `;` line comments.
#[cfg(test)]
pub(super) fn paren_balance(line: &str) -> i64 {
    let mut state = LexState::Normal;
    paren_balance_with_state(line, &mut state)
}

fn paren_balance_with_state(line: &str, state: &mut LexState) -> i64 {
    let mut balance = 0i64;
    for c in line.chars() {
        match (*state, c) {
            (LexState::InString, '"') => *state = LexState::Normal,
            (LexState::InString, _) => {}
            (LexState::InQuotedSymbol, '|') => *state = LexState::Normal,
            (LexState::InQuotedSymbol, _) => {}
            (LexState::Normal, '"') => *state = LexState::InString,
            (LexState::Normal, '|') => *state = LexState::InQuotedSymbol,
            (LexState::Normal, ';') => break,
            (LexState::Normal, '(') => balance += 1,
            (LexState::Normal, ')') => balance -= 1,
            (LexState::Normal, _) => {}
        }
    }
    balance
}

/// Prints the first unexpected z3 failure of the process to stderr (cancellations and
/// timeouts are expected: they become INCONCLUSIVE findings like the built-in solver's).
fn report(failure: Failure) -> Failure {
    static REPORTED: AtomicBool = AtomicBool::new(false);
    if let Failure::Broken(why) = &failure {
        if !REPORTED.swap(true, Ordering::Relaxed) {
            // Like `eprintln!`, but a closed stderr must not panic the check.
            let _ = writeln!(std::io::stderr().lock(), "warning: z3 query failed, answering Unknown: {}", why);
        }
    }
    failure
}
