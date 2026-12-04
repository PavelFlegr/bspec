//! Official PostgreSQL `libpq` bindings + collision-safe per-connection prepared statement cache + thread-safe PgPool.
//! Uses `PQprepare` + `PQexecPrepared` and enforces transaction state hygiene on pool release.

const std = @import("std");
const Io = std.Io;
const Allocator = std.mem.Allocator;

const PGconn = opaque {};
const PGresult = opaque {};

const CONNECTION_OK: c_int = 0;
const PQTRANS_IDLE: c_int = 0;
const PQTRANS_INERROR: c_int = 3;
const PGRES_COMMAND_OK: c_int = 1;
const PGRES_TUPLES_OK: c_int = 2;
const PG_DIAG_SQLSTATE: c_int = 'C';

extern "c" fn PQconnectdb(conninfo: [*:0]const u8) ?*PGconn;
extern "c" fn PQstatus(conn: *const PGconn) c_int;
extern "c" fn PQtransactionStatus(conn: *const PGconn) c_int;
extern "c" fn PQfinish(conn: *PGconn) void;
extern "c" fn PQexec(conn: *PGconn, command: [*:0]const u8) ?*PGresult;
extern "c" fn PQprepare(
    conn: *PGconn,
    stmtName: [*:0]const u8,
    query: [*:0]const u8,
    nParams: c_int,
    paramTypes: ?[*]const u32,
) ?*PGresult;
extern "c" fn PQexecPrepared(
    conn: *PGconn,
    stmtName: [*:0]const u8,
    nParams: c_int,
    paramValues: ?[*]const ?[*:0]const u8,
    paramLengths: ?[*]const c_int,
    paramFormats: ?[*]const c_int,
    resultFormat: c_int,
) ?*PGresult;
extern "c" fn PQresultStatus(res: *const PGresult) c_int;
extern "c" fn PQntuples(res: *const PGresult) c_int;
extern "c" fn PQnfields(res: *const PGresult) c_int;
extern "c" fn PQfname(res: *const PGresult, column_number: c_int) ?[*:0]const u8;
extern "c" fn PQgetisnull(res: *const PGresult, row_number: c_int, column_number: c_int) c_int;
extern "c" fn PQgetvalue(res: *const PGresult, row_number: c_int, column_number: c_int) ?[*:0]const u8;
extern "c" fn PQgetlength(res: *const PGresult, row_number: c_int, column_number: c_int) c_int;
extern "c" fn PQcmdStatus(res: *PGresult) ?[*:0]const u8;
extern "c" fn PQcmdTuples(res: *PGresult) ?[*:0]const u8;
extern "c" fn PQresultErrorField(res: *const PGresult, fieldcode: c_int) ?[*:0]const u8;
extern "c" fn PQclear(res: *PGresult) void;

fn dupeZ(a: Allocator, s: []const u8) Allocator.Error![:0]u8 {
    const buf = try a.allocSentinel(u8, s.len, 0);
    @memcpy(buf, s);
    return buf;
}

pub const PgError = error{
    ConnectionFailed,
    QueryError,
    UniqueViolation,
    OutOfMemory,
};

pub const Row = struct {
    cols: []const []const u8,
    vals: []const ?[]const u8,

    pub inline fn getStr(self: Row, name: []const u8) []const u8 {
        for (self.cols, 0..) |c, i| {
            if (std.mem.eql(u8, c, name)) {
                return self.vals[i] orelse "";
            }
        }
        return "";
    }

    pub inline fn getInt(self: Row, name: []const u8) i64 {
        const s = self.getStr(name);
        if (s.len == 0) return 0;
        return std.fmt.parseInt(i64, s, 10) catch 0;
    }

    pub inline fn getBool(self: Row, name: []const u8) bool {
        const s = self.getStr(name);
        return s.len > 0 and (s[0] == 't' or s[0] == 'T' or s[0] == '1');
    }

    pub inline fn getIdxStr(self: Row, idx: usize) []const u8 {
        if (idx >= self.vals.len) return "";
        return self.vals[idx] orelse "";
    }

    pub inline fn getIdxInt(self: Row, idx: usize) i64 {
        const s = self.getIdxStr(idx);
        if (s.len == 0) return 0;
        return std.fmt.parseInt(i64, s, 10) catch 0;
    }

    pub inline fn getIdxBool(self: Row, idx: usize) bool {
        const s = self.getIdxStr(idx);
        return s.len > 0 and (s[0] == 't' or s[0] == 'T' or s[0] == '1');
    }
};

pub const QueryResult = struct {
    cols: []const []const u8 = &.{},
    rows: []const Row = &.{},
    rows_affected: u64 = 0,
};

pub const PreparedStmt = struct {
    sql: [:0]u8,
    n_params: c_int,
    stmt_name: [:0]u8,
};

pub const PgConn = struct {
    raw: *PGconn,
    gpa: Allocator,
    broken: bool = false,
    /// Collision-safe per-connection prepared statement cache keyed by exact SQL string.
    prepared: std.StringHashMapUnmanaged(PreparedStmt) = .empty,
    next_stmt_id: u32 = 0,

    pub fn connect(gpa: Allocator, conninfo_z: [*:0]const u8) PgError!*PgConn {
        const raw = PQconnectdb(conninfo_z) orelse return PgError.ConnectionFailed;
        if (PQstatus(raw) != CONNECTION_OK) {
            PQfinish(raw);
            return PgError.ConnectionFailed;
        }
        const conn = gpa.create(PgConn) catch {
            PQfinish(raw);
            return PgError.OutOfMemory;
        };
        conn.* = .{ .raw = raw, .gpa = gpa };
        return conn;
    }

    pub fn close(self: *PgConn) void {
        var it = self.prepared.valueIterator();
        while (it.next()) |v| {
            self.gpa.free(v.sql);
            self.gpa.free(v.stmt_name);
        }
        self.prepared.deinit(self.gpa);
        PQfinish(self.raw);
        self.gpa.destroy(self);
    }

    pub fn simpleQuery(self: *PgConn, sql: [:0]const u8) PgError!void {
        const res = PQexec(self.raw, sql.ptr) orelse {
            self.broken = true;
            return PgError.ConnectionFailed;
        };
        defer PQclear(res);
        const st = PQresultStatus(res);
        if (st != PGRES_COMMAND_OK and st != PGRES_TUPLES_OK) {
            if (PQstatus(self.raw) != CONNECTION_OK) self.broken = true;
            return PgError.QueryError;
        }
    }

    /// Ensures the connection is not left in an open or aborted transaction block.
    pub fn ensureIdle(self: *PgConn) void {
        if (!self.broken and PQstatus(self.raw) == CONNECTION_OK and PQtransactionStatus(self.raw) != PQTRANS_IDLE) {
            if (PQexec(self.raw, "ROLLBACK")) |res| {
                PQclear(res);
            } else {
                self.broken = true;
            }
        }
    }

    /// Commits an active transaction only when PostgreSQL has not marked the transaction aborted,
    /// and verifies `PQcmdStatus` reports `"COMMIT"` rather than a silent `"ROLLBACK"`.
    pub fn commit(self: *PgConn) PgError!void {
        if (PQstatus(self.raw) != CONNECTION_OK) {
            self.broken = true;
            return PgError.ConnectionFailed;
        }
        if (PQtransactionStatus(self.raw) == PQTRANS_INERROR) {
            self.ensureIdle();
            return PgError.QueryError;
        }
        const res = PQexec(self.raw, "COMMIT") orelse {
            self.broken = true;
            return PgError.ConnectionFailed;
        };
        defer PQclear(res);
        const st = PQresultStatus(res);
        if (st != PGRES_COMMAND_OK and st != PGRES_TUPLES_OK) {
            if (PQstatus(self.raw) != CONNECTION_OK) self.broken = true;
            self.ensureIdle();
            return PgError.QueryError;
        }
        const cmd = if (PQcmdStatus(res)) |p| std.mem.span(p) else "";
        if (!std.mem.eql(u8, cmd, "COMMIT")) {
            return PgError.QueryError;
        }
    }

    fn getOrPrepare(self: *PgConn, sql: [:0]const u8, n_params: c_int) PgError![:0]const u8 {
        if (self.prepared.get(sql)) |entry| {
            if (entry.n_params != n_params) return PgError.QueryError;
            return entry.stmt_name;
        }

        var name_buf: [16]u8 = undefined;
        const name_slice = std.fmt.bufPrint(&name_buf, "s{d}", .{self.next_stmt_id}) catch return PgError.OutOfMemory;
        self.next_stmt_id += 1;

        const sql_z = dupeZ(self.gpa, sql) catch return PgError.OutOfMemory;
        errdefer self.gpa.free(sql_z);
        const name_z = dupeZ(self.gpa, name_slice) catch return PgError.OutOfMemory;
        errdefer self.gpa.free(name_z);

        const pres = PQprepare(self.raw, name_z.ptr, sql.ptr, n_params, null) orelse {
            self.broken = true;
            return PgError.ConnectionFailed;
        };
        defer PQclear(pres);
        if (PQresultStatus(pres) != PGRES_COMMAND_OK) {
            if (PQstatus(self.raw) != CONNECTION_OK) self.broken = true;
            return PgError.QueryError;
        }
        self.prepared.put(self.gpa, sql_z, .{
            .sql = sql_z,
            .n_params = n_params,
            .stmt_name = name_z,
        }) catch return PgError.OutOfMemory;
        return name_z;
    }

    pub fn validateTextParams(params: []const ?[]const u8) PgError!void {
        for (params) |mp| {
            if (mp) |p| {
                // Reject embedded NUL bytes so C-string text parameters can never silently truncate.
                if (std.mem.indexOfScalar(u8, p, 0) != null) return PgError.QueryError;
            }
        }
    }

    pub fn query(self: *PgConn, arena: Allocator, sql: [:0]const u8, params: []const ?[]const u8) PgError!QueryResult {
        try validateTextParams(params);
        const stmt_name = try self.getOrPrepare(sql, @intCast(params.len));

        // Stack-allocated param pointer array for <= 16 params (zero heap alloc!)
        var stack_ptrs: [16]?[*:0]const u8 = undefined;
        const param_ptrs: []?[*:0]const u8 = if (params.len <= 16)
            stack_ptrs[0..params.len]
        else
            arena.alloc(?[*:0]const u8, params.len) catch return PgError.OutOfMemory;

        for (params, 0..) |mp, i| {
            if (mp) |p| {
                param_ptrs[i] = dupeZ(arena, p) catch return PgError.OutOfMemory;
            } else {
                param_ptrs[i] = null;
            }
        }

        const res = PQexecPrepared(
            self.raw,
            stmt_name.ptr,
            @intCast(params.len),
            if (params.len > 0) param_ptrs.ptr else null,
            null,
            null,
            0,
        ) orelse {
            self.broken = true;
            return PgError.ConnectionFailed;
        };
        defer PQclear(res);

        const st = PQresultStatus(res);
        if (st != PGRES_COMMAND_OK and st != PGRES_TUPLES_OK) {
            if (PQstatus(self.raw) != CONNECTION_OK) self.broken = true;
            if (PQresultErrorField(res, PG_DIAG_SQLSTATE)) |sqlstate_ptr| {
                if (std.mem.eql(u8, std.mem.span(sqlstate_ptr), "23505")) {
                    return PgError.UniqueViolation;
                }
            }
            return PgError.QueryError;
        }

        var rows_affected: u64 = 0;
        if (PQcmdTuples(res)) |ct| {
            const ct_s = std.mem.span(ct);
            if (ct_s.len > 0) rows_affected = std.fmt.parseInt(u64, ct_s, 10) catch 0;
        }

        const ncols_i = PQnfields(res);
        const nrows_i = PQntuples(res);
        if (ncols_i <= 0 or nrows_i <= 0) {
            return .{ .rows_affected = rows_affected };
        }
        const ncols: usize = @intCast(ncols_i);
        const nrows: usize = @intCast(nrows_i);

        const cols = arena.alloc([]const u8, ncols) catch return PgError.OutOfMemory;
        for (0..ncols) |ci| {
            const nm = PQfname(res, @intCast(ci));
            cols[ci] = if (nm) |p| arena.dupe(u8, std.mem.span(p)) catch return PgError.OutOfMemory else "";
        }

        const rows = arena.alloc(Row, nrows) catch return PgError.OutOfMemory;
        for (0..nrows) |ri| {
            const vals = arena.alloc(?[]const u8, ncols) catch return PgError.OutOfMemory;
            for (0..ncols) |ci| {
                if (PQgetisnull(res, @intCast(ri), @intCast(ci)) != 0) {
                    vals[ci] = null;
                } else if (PQgetvalue(res, @intCast(ri), @intCast(ci))) |vp| {
                    const vlen: usize = @intCast(PQgetlength(res, @intCast(ri), @intCast(ci)));
                    vals[ci] = arena.dupe(u8, vp[0..vlen]) catch return PgError.OutOfMemory;
                } else {
                    vals[ci] = "";
                }
            }
            rows[ri] = .{ .cols = cols, .vals = vals };
        }
        return .{ .cols = cols, .rows = rows, .rows_affected = rows_affected };
    }
};

pub const PgPool = struct {
    gpa: Allocator,
    io: Io,
    url_z: [:0]u8,
    max_conns: usize,
    mutex: Io.Mutex = .init,
    cond: Io.Condition = .init,
    idle: std.ArrayList(*PgConn) = .empty,
    total: usize = 0,

    pub fn init(gpa: Allocator, io: Io, url: []const u8, max_conns: usize) PgPool {
        return .{
            .gpa = gpa,
            .io = io,
            .url_z = dupeZ(gpa, url) catch @panic("OOM"),
            .max_conns = if (max_conns == 0) 64 else max_conns,
        };
    }

    pub fn deinit(self: *PgPool) void {
        self.mutex.lockUncancelable(self.io);
        for (self.idle.items) |conn| {
            conn.close();
        }
        self.idle.deinit(self.gpa);
        self.total = 0;
        self.mutex.unlock(self.io);
        self.gpa.free(self.url_z);
    }

    pub fn acquire(self: *PgPool) PgError!*PgConn {
        self.mutex.lockUncancelable(self.io);
        while (true) {
            if (self.idle.items.len > 0) {
                const conn = self.idle.pop().?;
                self.mutex.unlock(self.io);
                return conn;
            }
            if (self.total < self.max_conns) {
                self.total += 1;
                self.mutex.unlock(self.io);
                const conn = PgConn.connect(self.gpa, self.url_z) catch |err| {
                    self.mutex.lockUncancelable(self.io);
                    self.total -= 1;
                    self.cond.signal(self.io);
                    self.mutex.unlock(self.io);
                    return err;
                };
                return conn;
            }
            self.cond.waitUncancelable(self.io, &self.mutex);
        }
    }

    pub fn release(self: *PgPool, conn: *PgConn) void {
        // Ensure no open or aborted transaction / row lock ever leaks into the idle pool.
        conn.ensureIdle();

        if (conn.broken or PQstatus(conn.raw) != CONNECTION_OK or PQtransactionStatus(conn.raw) != PQTRANS_IDLE) {
            conn.close();
            self.mutex.lockUncancelable(self.io);
            self.total -= 1;
            self.cond.signal(self.io);
            self.mutex.unlock(self.io);
            return;
        }

        self.mutex.lockUncancelable(self.io);
        self.idle.append(self.gpa, conn) catch {
            self.total -= 1;
            self.cond.signal(self.io);
            self.mutex.unlock(self.io);
            conn.close();
            return;
        };
        self.cond.signal(self.io);
        self.mutex.unlock(self.io);
    }

    pub fn ping(self: *PgPool) bool {
        const conn = self.acquire() catch return false;
        const ok = if (conn.simpleQuery("SELECT 1")) |_| true else |_| false;
        self.release(conn);
        return ok;
    }
};

test "PgConn NUL byte parameter rejection and PgPool deinit hygiene" {
    const gpa = std.testing.allocator;
    var threaded: Io.Threaded = .init(gpa, .{});
    defer threaded.deinit();

    var pool = PgPool.init(gpa, threaded.io(), "postgres://postgres:postgres@127.0.0.1:5432/test", 8);
    defer pool.deinit();

    try PgConn.validateTextParams(&.{ "safe", null, "123" });
    try std.testing.expectError(PgError.QueryError, PgConn.validateTextParams(&.{"ab\x00cd"}));
}
