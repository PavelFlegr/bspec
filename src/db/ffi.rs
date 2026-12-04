//! Minimal FFI wrapper around system `libsqlite3` (zero external crates).

use std::cell::Cell;
use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int, c_void};
use std::ptr;

enum Sqlite3 {}
enum Sqlite3Stmt {}

const SQLITE_OK: c_int = 0;
const SQLITE_ROW: c_int = 100;
const SQLITE_DONE: c_int = 101;
const SQLITE_TRANSIENT: isize = -1;
const SQLITE_NULL: c_int = 5;
/// Primary result codes of lock contention: another connection holds a lock this statement
/// needs (`BUSY`), or a shared-cache table lock (`LOCKED`).
const SQLITE_BUSY: c_int = 5;
const SQLITE_LOCKED: c_int = 6;

#[link(name = "sqlite3")]
extern "C" {
    fn sqlite3_open(filename: *const c_char, pp_db: *mut *mut Sqlite3) -> c_int;
    fn sqlite3_close(db: *mut Sqlite3) -> c_int;
    fn sqlite3_errmsg(db: *mut Sqlite3) -> *const c_char;
    fn sqlite3_errcode(db: *mut Sqlite3) -> c_int;
    fn sqlite3_exec(
        db: *mut Sqlite3,
        sql: *const c_char,
        cb: *const c_void,
        arg: *mut c_void,
        errmsg: *mut *mut c_char,
    ) -> c_int;
    fn sqlite3_free(ptr: *mut c_void);
    fn sqlite3_prepare_v2(
        db: *mut Sqlite3,
        sql: *const c_char,
        n_byte: c_int,
        pp_stmt: *mut *mut Sqlite3Stmt,
        pz_tail: *mut *const c_char,
    ) -> c_int;
    fn sqlite3_bind_int64(stmt: *mut Sqlite3Stmt, idx: c_int, val: i64) -> c_int;
    fn sqlite3_bind_text(
        stmt: *mut Sqlite3Stmt,
        idx: c_int,
        val: *const c_char,
        n: c_int,
        destructor: isize,
    ) -> c_int;
    fn sqlite3_bind_null(stmt: *mut Sqlite3Stmt, idx: c_int) -> c_int;
    fn sqlite3_step(stmt: *mut Sqlite3Stmt) -> c_int;
    fn sqlite3_finalize(stmt: *mut Sqlite3Stmt) -> c_int;
    fn sqlite3_column_int64(stmt: *mut Sqlite3Stmt, col: c_int) -> i64;
    fn sqlite3_column_type(stmt: *mut Sqlite3Stmt, col: c_int) -> c_int;
    fn sqlite3_column_text(stmt: *mut Sqlite3Stmt, col: c_int) -> *const u8;
    fn sqlite3_column_bytes(stmt: *mut Sqlite3Stmt, col: c_int) -> c_int;
    fn sqlite3_last_insert_rowid(db: *mut Sqlite3) -> i64;
    fn sqlite3_changes(db: *mut Sqlite3) -> c_int;
}

/// Converts a UTF-8 text byte length into `c_int` for `sqlite3_bind_text`, rejecting
/// inputs over `c_int::MAX` (~2 GiB) rather than truncating to a negative `nByte`.
pub(super) fn checked_text_len(len: usize) -> Result<c_int, String> {
    c_int::try_from(len).map_err(|_| "text value exceeds SQLite maximum length".to_string())
}

/// Converts a NUL-terminated SQL statement's byte length into `c_int` for `sqlite3_prepare_v2`.
pub(super) fn checked_sql_len(bytes_with_nul: usize) -> Result<c_int, String> {
    c_int::try_from(bytes_with_nul).map_err(|_| "sql statement exceeds SQLite maximum length".to_string())
}

/// Converts a 0-based parameter index into SQLite's 1-based `c_int` parameter slot.
pub(super) fn checked_param_index(zero_based: usize) -> Result<c_int, String> {
    zero_based
        .checked_add(1)
        .and_then(|idx| c_int::try_from(idx).ok())
        .ok_or_else(|| "too many SQL bind parameters".to_string())
}

pub enum BindVal<'a> {
    Int(i64),
    Text(&'a str),
    OptText(Option<&'a str>),
    OptInt(Option<i64>),
}

pub struct Db {
    handle: *mut Sqlite3,
    /// Set when a statement failed because another connection held a lock it needed (see
    /// `take_contention`). Kept beside the error rather than in its message: messages echo
    /// user input, so a marker in the text could be forged by a request.
    contention: Cell<bool>,
}

impl Drop for Db {
    fn drop(&mut self) {
        if !self.handle.is_null() {
            unsafe { sqlite3_close(self.handle) };
        }
    }
}

impl Db {
    /// Opens (or creates) the DB at `path` and atomically upgrades it to the current schema.
    pub fn open(path: &str) -> Result<Self, String> {
        let db = Self::connect(path)?;
        // Another process (`load` while the studio runs) may hold the file's lock for a
        // moment; wait for it rather than failing the statement with SQLITE_BUSY.
        db.exec("PRAGMA busy_timeout = 5000;")?;
        db.init_schema()?;
        db.exec("PRAGMA foreign_keys = ON;")?;
        Ok(db)
    }

    /// A plain connection, schema untouched.
    pub(super) fn connect(path: &str) -> Result<Self, String> {
        let cpath = CString::new(path).map_err(|_| "invalid db path".to_string())?;
        let mut handle: *mut Sqlite3 = ptr::null_mut();
        let rc = unsafe { sqlite3_open(cpath.as_ptr(), &mut handle) };
        // Dropping the wrapper closes a handle that was allocated despite the error.
        let db = Self { handle, contention: Cell::new(false) };
        if rc != SQLITE_OK {
            return Err(if handle.is_null() { "sqlite3_open failed".to_string() } else { db.last_error() });
        }
        Ok(db)
    }

    pub fn exec(&self, sql: &str) -> Result<(), String> {
        let csql = CString::new(sql).map_err(|_| "invalid sql".to_string())?;
        checked_sql_len(csql.as_bytes_with_nul().len())?;
        let mut errmsg: *mut c_char = ptr::null_mut();
        let rc = unsafe {
            sqlite3_exec(
                self.handle,
                csql.as_ptr(),
                ptr::null(),
                ptr::null_mut(),
                &mut errmsg,
            )
        };
        if rc != SQLITE_OK {
            let msg = if errmsg.is_null() {
                self.last_error()
            } else {
                let s = unsafe { CStr::from_ptr(errmsg) }.to_string_lossy().into_owned();
                unsafe { sqlite3_free(errmsg as *mut c_void) };
                self.note_contention(rc);
                s
            };
            return Err(msg);
        }
        Ok(())
    }

    fn last_error(&self) -> String {
        let message = unsafe { CStr::from_ptr(sqlite3_errmsg(self.handle)) }.to_string_lossy().into_owned();
        self.note_contention(unsafe { sqlite3_errcode(self.handle) });
        message
    }

    /// Records that a statement failed with result code `code` if lock contention caused it.
    fn note_contention(&self, code: c_int) {
        if matches!(code & 0xff, SQLITE_BUSY | SQLITE_LOCKED) {
            self.contention.set(true);
        }
    }

    /// Whether a statement failed because another connection held a lock it needed (it gave
    /// up after `busy_timeout`) since the last call; clears the record. Such a statement
    /// changed nothing, so a caller that rolls back what it began may tell its client to
    /// retry. Call it before a unit of work to forget older failures, and after it fails to
    /// tell contention from other errors.
    pub fn take_contention(&self) -> bool {
        self.contention.replace(false)
    }

    pub fn execute(&self, sql: &str, params: &[BindVal<'_>]) -> Result<i64, String> {
        let stmt = self.prepare_and_bind(sql, params)?;
        let rc = unsafe { sqlite3_step(stmt) };
        unsafe { sqlite3_finalize(stmt) };
        if rc != SQLITE_DONE && rc != SQLITE_ROW {
            return Err(self.last_error());
        }
        Ok(unsafe { sqlite3_last_insert_rowid(self.handle) })
    }

    pub fn query<T, F>(&self, sql: &str, params: &[BindVal<'_>], mut f: F) -> Result<Vec<T>, String>
    where
        F: FnMut(&Row) -> T,
    {
        let stmt = self.prepare_and_bind(sql, params)?;
        let mut rows = Vec::new();
        loop {
            let rc = unsafe { sqlite3_step(stmt) };
            if rc == SQLITE_ROW {
                rows.push(f(&Row { stmt }));
            } else if rc == SQLITE_DONE {
                break;
            } else {
                unsafe { sqlite3_finalize(stmt) };
                return Err(self.last_error());
            }
        }
        unsafe { sqlite3_finalize(stmt) };
        Ok(rows)
    }

    /// Runs `sql`, whose first column is a parent row's id, and groups the rows `f` reads by
    /// that id, keeping their order. One query for all children instead of one per parent:
    /// a spec with 19 500 actions made rendering run as many queries for their branches.
    pub fn query_grouped<T, F>(&self, sql: &str, params: &[BindVal<'_>], mut f: F) -> Result<HashMap<i64, Vec<T>>, String>
    where
        F: FnMut(&Row) -> T,
    {
        let mut grouped: HashMap<i64, Vec<T>> = HashMap::new();
        for (parent, item) in self.query(sql, params, |r| (r.int(0), f(r)))? {
            grouped.entry(parent).or_default().push(item);
        }
        Ok(grouped)
    }

    fn prepare_and_bind(&self, sql: &str, params: &[BindVal<'_>]) -> Result<*mut Sqlite3Stmt, String> {
        let csql = CString::new(sql).map_err(|_| "invalid sql".to_string())?;
        let n_byte = checked_sql_len(csql.as_bytes_with_nul().len())?;
        let mut stmt: *mut Sqlite3Stmt = ptr::null_mut();
        let rc = unsafe {
            sqlite3_prepare_v2(self.handle, csql.as_ptr(), n_byte, &mut stmt, ptr::null_mut())
        };
        if rc != SQLITE_OK {
            return Err(self.last_error());
        }
        if let Err(err) = self.bind_params(stmt, params) {
            unsafe { sqlite3_finalize(stmt) };
            return Err(err);
        }
        Ok(stmt)
    }

    fn bind_params(&self, stmt: *mut Sqlite3Stmt, params: &[BindVal<'_>]) -> Result<(), String> {
        for (i, p) in params.iter().enumerate() {
            let idx = checked_param_index(i)?;
            let brc = match p {
                BindVal::Int(v) => unsafe { sqlite3_bind_int64(stmt, idx, *v) },
                BindVal::Text(s) | BindVal::OptText(Some(s)) => {
                    let len = checked_text_len(s.len())?;
                    unsafe {
                        sqlite3_bind_text(
                            stmt,
                            idx,
                            s.as_ptr() as *const c_char,
                            len,
                            SQLITE_TRANSIENT,
                        )
                    }
                }
                BindVal::OptInt(Some(v)) => unsafe { sqlite3_bind_int64(stmt, idx, *v) },
                BindVal::OptText(None) | BindVal::OptInt(None) => unsafe { sqlite3_bind_null(stmt, idx) },
            };
            if brc != SQLITE_OK {
                return Err(self.last_error());
            }
        }
        Ok(())
    }

    /// Runs `body` in a transaction; any error, including a failed commit, rolls back
    /// so the connection is never left inside an open transaction. Uses a savepoint so
    /// calls nest: inside the web server's `begin_write` transaction it undoes just the
    /// failed part (a write that broke a layer view), and an import nested in it opens
    /// another.
    pub fn in_transaction<T>(&self, body: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
        self.exec("SAVEPOINT bspec_tx;")?;
        let result = body().and_then(|value| self.exec("RELEASE bspec_tx;").map(|_| value));
        if result.is_err() {
            let _ = self.exec("ROLLBACK TO bspec_tx; RELEASE bspec_tx;");
        }
        result
    }

    /// Starts the outermost transaction of a request that writes. `BEGIN IMMEDIATE` takes the
    /// write lock now, so from here until `commit` no other connection can commit: what the
    /// request reads (and checks its write against) is what it writes over. A plain
    /// `SAVEPOINT` only locks at its first read, and a check made before that could be
    /// overtaken by another process's commit. `in_transaction` savepoints nest inside.
    pub fn begin_write(&self) -> Result<(), String> {
        self.exec("BEGIN IMMEDIATE;")
    }

    /// Starts the outermost transaction of a request that only reads. Its first read fixes
    /// the DB version it sees until `commit`, so a response built from several queries
    /// never mixes two versions.
    pub fn begin_read(&self) -> Result<(), String> {
        self.exec("BEGIN DEFERRED;")
    }

    /// Commits the transaction `begin_write`/`begin_read` started. On an error (e.g. the
    /// commit waited too long for another process's readers) the transaction is still open:
    /// the caller must `rollback`.
    pub fn commit(&self) -> Result<(), String> {
        self.exec("COMMIT;")
    }

    /// Rolls back the open transaction, if any; there is nothing to report if none is open.
    pub fn rollback(&self) {
        let _ = self.exec("ROLLBACK;");
    }

    /// SQLite's `PRAGMA data_version`: it differs from the value this connection read last
    /// time if another connection (e.g. `bspec-rs load`) committed in between.
    pub fn data_version(&self) -> Result<i64, String> {
        Ok(self.query("PRAGMA data_version", &[], |r| r.int(0))?[0])
    }

    /// Rows changed by the last INSERT/UPDATE/DELETE (rows matched, for an UPDATE).
    pub fn changes(&self) -> i64 {
        unsafe { sqlite3_changes(self.handle) as i64 }
    }
}

pub struct Row {
    stmt: *mut Sqlite3Stmt,
}

impl Row {
    pub fn int(&self, col: c_int) -> i64 {
        debug_assert!(col >= 0);
        unsafe { sqlite3_column_int64(self.stmt, col) }
    }

    /// `None` for SQL NULL, which `int` would read as 0.
    pub fn opt_int(&self, col: c_int) -> Option<i64> {
        debug_assert!(col >= 0);
        if unsafe { sqlite3_column_type(self.stmt, col) } == SQLITE_NULL {
            None
        } else {
            Some(self.int(col))
        }
    }

    /// Reads the full stored text. The length comes from `sqlite3_column_bytes` rather than
    /// a NUL terminator, so text containing NUL reads back exactly as it was written.
    pub fn opt_text(&self, col: c_int) -> Option<String> {
        debug_assert!(col >= 0);
        // Per the SQLite docs, call column_text before column_bytes so the length refers
        // to the UTF-8 representation.
        let ptr = unsafe { sqlite3_column_text(self.stmt, col) };
        if ptr.is_null() {
            return None;
        }
        let len = usize::try_from(unsafe { sqlite3_column_bytes(self.stmt, col) }).unwrap_or(0);
        let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
        Some(String::from_utf8_lossy(bytes).into_owned())
    }

    pub fn text(&self, col: c_int) -> String {
        self.opt_text(col).unwrap_or_default()
    }
}
