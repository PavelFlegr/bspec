use std::collections::HashSet;

use crate::ast::*;

use super::expr::*;
use super::naming::*;
use super::router::emit_zig_http_router;
use super::stmts::{emit_zig_action, emit_zig_event_handler};

pub fn gen_app_zig(spec: &Spec, pkg: &str) -> String {
    let mut out = String::new();
    out.push_str(
        "//! Compiled by bspec-rs (Zig 0.17 cloud-native service runtime).\n\
         //! Uses `libpq` (PostgreSQL), `librabbitmq-c` (AMQP 0-9-1), pure-Zig `std.crypto` OIDC/JWT,\n\
         //! `std.Io` structured concurrency, `std.http` server/client, Prometheus metrics & OTLP tracing.\n\n\
         const std = @import(\"std\");\n\
         const Io = std.Io;\n\
         const Allocator = std.mem.Allocator;\n\
         pub const pg = @import(\"pg.zig\");\n\
         pub const amqp = @import(\"amqp.zig\");\n\
         pub const oidc = @import(\"oidc.zig\");\n\n",
    );
    out.push_str(&format!(
        "pub const SERVICE_NAME: []const u8 = {};\n\n",
        zig_str_lit(pkg)
    ));

    // 1. Group enum (`enum(u16)` supporting up to 65,535 groups)
    out.push_str("pub const Group = enum(u16) {\n");
    if spec.groups.is_empty() {
        out.push_str("    None = 0,\n");
    } else {
        let mut used_g = HashSet::new();
        for (i, g) in spec.groups.iter().enumerate() {
            out.push_str(&format!(
                "    {} = {},\n",
                unique_enum_member(&g.name, &mut used_g),
                i
            ));
        }
    }
    out.push_str(
        "\n    pub fn implies(self: Group, ancestor: Group) bool {\n\
         \x20       if (self == ancestor) return true;\n",
    );
    if !spec.groups.is_empty() {
        let mut any_anc = false;
        let mut arms = String::new();
        for (ci, cg) in spec.groups.iter().enumerate() {
            let mut ancs = Vec::new();
            for (ai, ag) in spec.groups.iter().enumerate() {
                if ci != ai
                    && spec
                        .group_closure
                        .get(ci)
                        .and_then(|r| r.get(ai))
                        .copied()
                        .unwrap_or(false)
                {
                    ancs.push(format!("ancestor == .{}", group_enum_member(spec, &ag.name)));
                }
            }
            if !ancs.is_empty() {
                any_anc = true;
                arms.push_str(&format!(
                    "            .{} => {},\n",
                    group_enum_member(spec, &cg.name),
                    ancs.join(" or ")
                ));
            }
        }
        if any_anc {
            out.push_str("        return switch (self) {\n");
            out.push_str(&arms);
            out.push_str("            else => false,\n        };\n");
        } else {
            out.push_str("        return false;\n");
        }
    } else {
        out.push_str("        return false;\n");
    }
    out.push_str("    }\n\n    pub fn fromName(s: []const u8) ?Group {\n");
    for g in &spec.groups {
        out.push_str(&format!(
            "        if (std.mem.eql(u8, s, {})) return .{};\n",
            zig_str_lit(&g.name),
            group_enum_member(spec, &g.name)
        ));
    }
    if spec.groups.is_empty() {
        out.push_str("        _ = s;\n");
    }
    out.push_str("        return null;\n    }\n};\n\n");

    // 2. Systems + `systemGroups(actor)` lookup + `SystemUrls`
    for s in &spec.systems {
        out.push_str(&format!(
            "pub const SYSTEM_{}: []const u8 = {};\n",
            sys_screaming_ident(spec, &s.name),
            zig_str_lit(&s.name)
        ));
    }
    out.push_str("\npub fn isDeclaredSystem(actor: []const u8) bool {\n");
    for s in &spec.systems {
        out.push_str(&format!(
            "    if (std.mem.eql(u8, actor, SYSTEM_{})) return true;\n",
            sys_screaming_ident(spec, &s.name)
        ));
    }
    if spec.systems.is_empty() {
        out.push_str("    _ = actor;\n");
    }
    out.push_str("    return false;\n}\n\n");

    out.push_str("pub fn systemGroups(actor: []const u8) []const Group {\n");
    for s in &spec.systems {
        let grp_lits: Vec<String> = s
            .group_idxs
            .iter()
            .filter_map(|&gi| spec.groups.get(gi))
            .map(|g| format!(".{}", group_enum_member(spec, &g.name)))
            .collect();
        if grp_lits.is_empty() {
            out.push_str(&format!(
                "    if (std.mem.eql(u8, actor, SYSTEM_{})) return &.{{}};\n",
                sys_screaming_ident(spec, &s.name)
            ));
        } else {
            out.push_str(&format!(
                "    if (std.mem.eql(u8, actor, SYSTEM_{})) return &.{{ {} }};\n",
                sys_screaming_ident(spec, &s.name),
                grp_lits.join(", ")
            ));
        }
    }
    if spec.systems.is_empty() {
        out.push_str("    _ = actor;\n");
    }
    out.push_str("    return &.{};\n}\n\n");

    out.push_str(
        "pub const SystemUrls = struct {\n    default_base: []const u8 = \"http://127.0.0.1:8081\",\n",
    );
    for s in &spec.systems {
        out.push_str(&format!(
            "    {}: []const u8 = \"http://127.0.0.1:8081\",\n",
            sys_url_field(spec, &s.name)
        ));
    }
    out.push_str("\n    pub fn fromEnv(env: *const std.process.Environ.Map) SystemUrls {\n");
    out.push_str(
        "        const def = env.get(\"DOWNSTREAM_BASE_URL\") orelse \"http://127.0.0.1:8081\";\n        return .{\n            .default_base = def,\n",
    );
    for s in &spec.systems {
        out.push_str(&format!(
            "            .{} = env.get(\"{}_URL\") orelse def,\n",
            sys_url_field(spec, &s.name),
            sys_screaming_ident(spec, &s.name)
        ));
    }
    out.push_str("        };\n    }\n};\n\n");

    // 3. Checked `i128` arithmetic, JSON escaping, URL encoding, socket timeouts & HTTP client helpers
    emit_common_helpers(&mut out);

    // 4. Resources & `<Res>State` (`enum(u16)` + `state_parent_map`)
    let mut db_rule_exprs: Vec<&Expr> = Vec::new();
    for rule in &spec.rules {
        let handled_in_mem = if let ExprKind::Quant {
            is_forall: true,
            var_name,
            res_idx: Some(rr),
            body,
            ..
        } = &rule.body.kind
        {
            emit_rule_expr(body, var_name, &spec.resources[*rr], *rr, "__ov", spec).is_some()
        } else {
            false
        };
        if !handled_in_mem {
            db_rule_exprs.push(&rule.body);
        }
    }
    let has_db_rules = !db_rule_exprs.is_empty();

    for (ridx, r) in spec.resources.iter().enumerate() {
        emit_resource_decl(spec, ridx, r, &mut out);
    }

    // 5. Action Outcomes (`enum(u16)` with all built-ins + faults) & Results
    for act in &spec.actions {
        emit_action_outcome_types(spec, act, &mut out);
    }

    // 6. Event queues & Metrics
    out.push_str("pub const SPEC_EVENT_QUEUES: []const []const u8 = &.{\n");
    for ev in &spec.events {
        out.push_str(&format!("    {},\n", zig_str_lit(&ev.name)));
    }
    out.push_str("};\n\n");

    emit_metrics_struct(spec, &mut out);

    // 7. Concrete `Runtime` struct
    emit_runtime_struct(spec, has_db_rules, &db_rule_exprs, &mut out);

    // 8. Embedded unit tests
    emit_embedded_tests(spec, &mut out);

    out
}

fn emit_common_helpers(out: &mut String) {
    out.push_str(
        "var g_trace_seq: std.atomic.Value(u64) = .init(1);\n\
         const HEX = \"0123456789abcdef\";\n\n\
         fn writeHex64(val: u64, dst: []u8) void {\n\
         \x20   var v = val;\n\
         \x20   var i: usize = 16;\n\
         \x20   while (i > 0) {\n\
         \x20       i -= 1;\n\
         \x20       dst[i] = HEX[@intCast(v & 0xf)];\n\
         \x20       v >>= 4;\n\
         \x20   }\n\
         }\n\n\
         pub fn isValidTraceparent(tp: []const u8) bool {\n\
         \x20   if (tp.len < 55) return false;\n\
         \x20   if (!std.mem.eql(u8, tp[0..3], \"00-\")) return false;\n\
         \x20   if (tp[35] != '-' or tp[52] != '-') return false;\n\
         \x20   var non_zero = false;\n\
         \x20   for (tp[3..35]) |c| {\n\
         \x20       if (!std.ascii.isHex(c)) return false;\n\
         \x20       if (c != '0') non_zero = true;\n\
         \x20   }\n\
         \x20   if (!non_zero) return false;\n\
         \x20   for (tp[36..52]) |c| if (!std.ascii.isHex(c)) return false;\n\
         \x20   for (tp[53..55]) |c| if (!std.ascii.isHex(c)) return false;\n\
         \x20   return true;\n\
         }\n\n\
         pub const TraceCtx = struct {\n\
         \x20   trace_id: [32]u8,\n\
         \x20   span_id: [16]u8,\n\
         \x20   header: [55]u8,\n\n\
         \x20   pub fn headerStr(self: *const TraceCtx) []const u8 {\n\
         \x20       return &self.header;\n\
         \x20   }\n\
         };\n\n\
         pub fn nextTraceCtx(io: Io, incoming: ?[]const u8) TraceCtx {\n\
         \x20   const nanos: u64 = @truncate(@as(u96, @bitCast(Io.Clock.Timestamp.now(io, .real).raw.nanoseconds)));\n\
         \x20   const seq = g_trace_seq.fetchAdd(1, .monotonic);\n\
         \x20   var span_id: [16]u8 = undefined;\n\
         \x20   writeHex64(nanos ^ (seq *% 0x9e3779b97f4a7c15), &span_id);\n\
         \x20   var trace_id: [32]u8 = undefined;\n\
         \x20   var parsed = false;\n\
         \x20   if (incoming) |tp| {\n\
         \x20       if (isValidTraceparent(tp)) {\n\
         \x20           for (tp[3..35], 0..) |c, idx| trace_id[idx] = std.ascii.toLower(c);\n\
         \x20           parsed = true;\n\
         \x20       }\n\
         \x20   }\n\
         \x20   if (!parsed) {\n\
         \x20       writeHex64((nanos *% 0x517cc1b727220a95) ^ seq, trace_id[0..16]);\n\
         \x20       writeHex64((seq *% 0x9e3779b97f4a7c15) ^ std.math.rotl(u64, nanos, 17), trace_id[16..32]);\n\
         \x20   }\n\
         \x20   var header: [55]u8 = undefined;\n\
         \x20   @memcpy(header[0..3], \"00-\");\n\
         \x20   @memcpy(header[3..35], &trace_id);\n\
         \x20   header[35] = '-';\n\
         \x20   @memcpy(header[36..52], &span_id);\n\
         \x20   @memcpy(header[52..55], \"-01\");\n\
         \x20   return .{ .trace_id = trace_id, .span_id = span_id, .header = header };\n\
         }\n\n\
         pub const TxFail = error{ Conflict, Rule, InvalidState, NotFound, LockedRowMissing, Db, OutOfMemory };\n\n\
         pub const IdempClaim = union(enum) {\n\
         \x20   claimed,\n\
         \x20   inflight,\n\
         \x20   done: struct {\n\
         \x20       outcome: []const u8,\n\
         \x20       value_json: ?[]const u8,\n\
         \x20   },\n\
         };\n\n\
         /// Constant-time comparison of internal service tokens using SHA-256 + `std.crypto.timing_safe.eql`.\n\
         pub fn constantTimeTokenEql(expected: []const u8, provided: []const u8) bool {\n\
         \x20   if (expected.len == 0) return false;\n\
         \x20   var ha: [32]u8 = undefined;\n\
         \x20   var hb: [32]u8 = undefined;\n\
         \x20   std.crypto.hash.sha2.Sha256.hash(expected, &ha, .{});\n\
         \x20   std.crypto.hash.sha2.Sha256.hash(provided, &hb, .{});\n\
         \x20   const eq = std.crypto.timing_safe.eql([32]u8, ha, hb);\n\
         \x20   return eq and (expected.len == provided.len);\n\
         }\n\n\
         pub fn setSocketTimeoutMs(fd: std.posix.socket_t, timeout_ms: u64) void {\n\
         \x20   const clamped = if (timeout_ms == 0) @as(u64, 1) else timeout_ms;\n\
         \x20   const tv = std.posix.timeval{\n\
         \x20       .sec = @intCast(clamped / 1000),\n\
         \x20       .usec = @intCast((clamped % 1000) * 1000),\n\
         \x20   };\n\
         \x20   std.posix.setsockopt(fd, std.posix.SOL.SOCKET, std.posix.SO.RCVTIMEO, std.mem.asBytes(&tv)) catch {};\n\
         \x20   std.posix.setsockopt(fd, std.posix.SOL.SOCKET, std.posix.SO.SNDTIMEO, std.mem.asBytes(&tv)) catch {};\n\
         }\n\n\
         pub const HttpFetchError = error{ HttpTimeout, HttpFailed };\n\n\
         pub fn fetchWithTimeout(\n\
         \x20   arena: Allocator,\n\
         \x20   client: *std.http.Client,\n\
         \x20   method: std.http.Method,\n\
         \x20   url: []const u8,\n\
         \x20   payload: ?[]const u8,\n\
         \x20   extra_headers: []const std.http.Header,\n\
         \x20   response_writer: ?*Io.Writer,\n\
         \x20   timeout_ms: u64,\n\
         ) HttpFetchError!std.http.Status {\n\
         \x20   const uri = std.Uri.parse(url) catch return error.HttpFailed;\n\
         \x20   const redirect_behavior: std.http.Client.Request.RedirectBehavior = if (payload == null) @fromBackingInt(@intCast(3)) else .unhandled;\n\
         \x20   var req = client.request(method, uri, .{\n\
         \x20       .redirect_behavior = redirect_behavior,\n\
         \x20       .headers = .{ .content_type = .{ .override = \"application/json\" } },\n\
         \x20       .extra_headers = extra_headers,\n\
         \x20   }) catch |err| return switch (err) {\n\
         \x20       error.Timeout, error.WouldBlock => error.HttpTimeout,\n\
         \x20       else => error.HttpFailed,\n\
         \x20   };\n\
         \x20   defer req.deinit();\n\
         \x20   if (req.connection) |conn| {\n\
         \x20       setSocketTimeoutMs(conn.stream_reader.stream.socket.handle, timeout_ms);\n\
         \x20   }\n\
         \x20   errdefer if (req.connection) |conn| {\n\
         \x20       conn.closing = true;\n\
         \x20   };\n\
         \x20   if (payload) |p| {\n\
         \x20       req.transfer_encoding = .{ .content_length = p.len };\n\
         \x20       var body = req.sendBodyUnflushed(&.{}) catch return error.HttpFailed;\n\
         \x20       body.writer.writeAll(p) catch return error.HttpFailed;\n\
         \x20       body.end() catch return error.HttpFailed;\n\
         \x20       if (req.connection) |conn| conn.flush() catch return error.HttpFailed;\n\
         \x20   } else {\n\
         \x20       req.sendBodiless() catch return error.HttpFailed;\n\
         \x20   }\n\
         \x20   const redir_buf: []u8 = if (redirect_behavior == .unhandled) &.{} else (arena.alloc(u8, 8 * 1024) catch return error.HttpFailed);\n\
         \x20   var response = req.receiveHead(redir_buf) catch {\n\
         \x20       if (req.connection) |conn| {\n\
         \x20           if (conn.stream_reader.err) |re| {\n\
         \x20               if (re == error.ConnectionTimedOut or re == error.Unexpected) return error.HttpTimeout;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       return error.HttpFailed;\n\
         \x20   };\n\
         \x20   const rw = response_writer orelse {\n\
         \x20       const r = response.reader(&.{});\n\
         \x20       _ = r.discardRemaining() catch {};\n\
         \x20       return response.head.status;\n\
         \x20   };\n\
         \x20   const decomp_buf: []u8 = switch (response.head.content_encoding) {\n\
         \x20       .identity => &.{},\n\
         \x20       .zstd => arena.alloc(u8, std.compress.zstd.default_window_len) catch return error.HttpFailed,\n\
         \x20       .deflate, .gzip => arena.alloc(u8, std.compress.flate.max_window_len) catch return error.HttpFailed,\n\
         \x20       .compress => return error.HttpFailed,\n\
         \x20   };\n\
         \x20   var transfer_buf: [64]u8 = undefined;\n\
         \x20   var decompress: std.http.Decompress = undefined;\n\
         \x20   const reader = response.readerDecompressing(&transfer_buf, &decompress, decomp_buf);\n\
         \x20   _ = reader.streamRemaining(rw) catch |err| switch (err) {\n\
         \x20       error.ReadFailed => {\n\
         \x20           if (response.bodyErr()) |be| {\n\
         \x20               if (be == error.ConnectionTimedOut or be == error.Unexpected) return error.HttpTimeout;\n\
         \x20           }\n\
         \x20           return error.HttpFailed;\n\
         \x20       },\n\
         \x20       else => return error.HttpFailed,\n\
         \x20   };\n\
         \x20   return response.head.status;\n\
         }\n\n\
         pub inline fn checkedAdd(a: i128, b: i128, ov: ?*bool) i128 {\n\
         \x20   const r = @addWithOverflow(a, b);\n\
         \x20   if (r[1] != 0) if (ov) |p| { p.* = true; };\n\
         \x20   return r[0];\n\
         }\n\n\
         pub inline fn checkedSub(a: i128, b: i128, ov: ?*bool) i128 {\n\
         \x20   const r = @subWithOverflow(a, b);\n\
         \x20   if (r[1] != 0) if (ov) |p| { p.* = true; };\n\
         \x20   return r[0];\n\
         }\n\n\
         pub inline fn checkedMul(a: i128, b: i128, ov: ?*bool) i128 {\n\
         \x20   const r = @mulWithOverflow(a, b);\n\
         \x20   if (r[1] != 0) if (ov) |p| { p.* = true; };\n\
         \x20   return r[0];\n\
         }\n\n\
         pub inline fn checkedNeg(a: i128, ov: ?*bool) i128 {\n\
         \x20   const r = @subWithOverflow(@as(i128, 0), a);\n\
         \x20   if (r[1] != 0) if (ov) |p| { p.* = true; };\n\
         \x20   return r[0];\n\
         }\n\n\
         pub inline fn checkedToI64(a: i128, ov: ?*bool) i64 {\n\
         \x20   return std.math.cast(i64, a) orelse {\n\
         \x20       if (ov) |p| p.* = true;\n\
         \x20       return 0;\n\
         \x20   };\n\
         }\n\n\
         fn fmtInt(arena: Allocator, v: i64) []const u8 {\n\
         \x20   return std.fmt.allocPrint(arena, \"{d}\", .{v}) catch \"0\";\n\
         }\n\n\
         fn fmtInt128(arena: Allocator, v: i128) []const u8 {\n\
         \x20   return std.fmt.allocPrint(arena, \"{d}\", .{v}) catch \"0\";\n\
         }\n\n\
         fn fmtBool(v: bool) []const u8 {\n\
         \x20   return if (v) \"true\" else \"false\";\n\
         }\n\n\
         pub fn writeJsonStr(w: *Io.Writer, s: []const u8) Io.Writer.Error!void {\n\
         \x20   try w.writeByte('\"');\n\
         \x20   for (s) |b| {\n\
         \x20       switch (b) {\n\
         \x20           '\"' => try w.writeAll(\"\\\\\\\"\"),\n\
         \x20           '\\\\' => try w.writeAll(\"\\\\\\\\\"),\n\
         \x20           0x08 => try w.writeAll(\"\\\\b\"),\n\
         \x20           0x0c => try w.writeAll(\"\\\\f\"),\n\
         \x20           '\\n' => try w.writeAll(\"\\\\n\"),\n\
         \x20           '\\r' => try w.writeAll(\"\\\\r\"),\n\
         \x20           '\\t' => try w.writeAll(\"\\\\t\"),\n\
         \x20           else => {\n\
         \x20               if (b < 0x20) {\n\
         \x20                   try w.print(\"\\\\u00{x:0>2}\", .{b});\n\
         \x20               } else {\n\
         \x20                   try w.writeByte(b);\n\
         \x20               }\n\
         \x20           },\n\
         \x20       }\n\
         \x20   }\n\
         \x20   try w.writeByte('\"');\n\
         }\n\n\
         pub fn writeUrlPathSeg(w: *Io.Writer, s: []const u8) Io.Writer.Error!void {\n\
         \x20   const HEX_UPPER = \"0123456789ABCDEF\";\n\
         \x20   for (s) |b| {\n\
         \x20       if (std.ascii.isAlphanumeric(b) or b == '-' or b == '.' or b == '_' or b == '~') {\n\
         \x20           try w.writeByte(b);\n\
         \x20       } else {\n\
         \x20           try w.writeByte('%');\n\
         \x20           try w.writeByte(HEX_UPPER[b >> 4]);\n\
         \x20           try w.writeByte(HEX_UPPER[b & 0xf]);\n\
         \x20       }\n\
         \x20   }\n\
         }\n\n\
         pub fn percentDecode(arena: Allocator, s: []const u8, plus_as_space: bool) []const u8 {\n\
         \x20   var needs_decode = false;\n\
         \x20   for (s) |b| {\n\
         \x20       if (b == '%' or (plus_as_space and b == '+')) { needs_decode = true; break; }\n\
         \x20   }\n\
         \x20   if (!needs_decode) return s;\n\
         \x20   const buf = arena.alloc(u8, s.len) catch return s;\n\
         \x20   var i: usize = 0;\n\
         \x20   var o: usize = 0;\n\
         \x20   while (i < s.len) {\n\
         \x20       if (s[i] == '%' and i + 2 < s.len and std.ascii.isHex(s[i + 1]) and std.ascii.isHex(s[i + 2])) {\n\
         \x20           const hi = std.fmt.charToDigit(s[i + 1], 16) catch unreachable;\n\
         \x20           const lo = std.fmt.charToDigit(s[i + 2], 16) catch unreachable;\n\
         \x20           buf[o] = (hi << 4) | lo;\n\
         \x20           o += 1;\n\
         \x20           i += 3;\n\
         \x20       } else if (plus_as_space and s[i] == '+') {\n\
         \x20           buf[o] = ' ';\n\
         \x20           o += 1;\n\
         \x20           i += 1;\n\
         \x20       } else {\n\
         \x20           buf[o] = s[i];\n\
         \x20           o += 1;\n\
         \x20           i += 1;\n\
         \x20       }\n\
         \x20   }\n\
         \x20   return buf[0..o];\n\
         }\n\n\
         fn buildOutboxEnvelope(arena: Allocator, payload: []const u8, traceparent: []const u8) ![]const u8 {\n\
         \x20   var w: Io.Writer.Allocating = .init(arena);\n\
         \x20   try w.writer.writeAll(\"{\\\"payload\\\":\");\n\
         \x20   try writeJsonStr(&w.writer, payload);\n\
         \x20   try w.writer.writeAll(\",\\\"traceparent\\\":\");\n\
         \x20   try writeJsonStr(&w.writer, traceparent);\n\
         \x20   try w.writer.writeByte('}');\n\
         \x20   return w.written();\n\
         }\n\n\
         fn hashEventPayload(arena: Allocator, body: []const u8) []const u8 {\n\
         \x20   var digest: [32]u8 = undefined;\n\
         \x20   std.crypto.hash.sha2.Sha256.hash(body, &digest, .{});\n\
         \x20   const hex = arena.alloc(u8, 64) catch return \"\";\n\
         \x20   for (digest, 0..) |b, idx| {\n\
         \x20       hex[idx * 2] = HEX[b >> 4];\n\
         \x20       hex[idx * 2 + 1] = HEX[b & 0xf];\n\
         \x20   }\n\
         \x20   return hex;\n\
         }\n\n",
    );
}

fn emit_resource_decl(spec: &Spec, ridx: usize, r: &ResourceDecl, out: &mut String) {
    let rp = res_type_ident(spec, &r.name);
    let rfields = resolve_resource_fields(r);
    let has_user_id = rfields.iter().any(|rf| rf.decl.name == "id");
    let has_user_ver = rfields.iter().any(|rf| rf.decl.name == "version");

    if !r.states.is_empty() {
        out.push_str(&format!("pub const {}State = enum(u16) {{\n", rp));
        let mut used_st = HashSet::new();
        for (si, st) in r.states.iter().enumerate() {
            out.push_str(&format!(
                "    {} = {},\n",
                unique_enum_member(st, &mut used_st),
                si
            ));
        }
        let def = r
            .initial_state
            .as_deref()
            .unwrap_or_else(|| r.states[0].as_str());
        out.push_str("\n    pub fn asStr(self: @This()) []const u8 {\n        return switch (self) {\n");
        for st in &r.states {
            out.push_str(&format!(
                "            .{} => {},\n",
                state_enum_member(r, st),
                zig_str_lit(st)
            ));
        }
        out.push_str("        };\n    }\n\n    pub fn fromDb(s: []const u8) @This() {\n");
        for st in &r.states {
            out.push_str(&format!(
                "        if (std.mem.eql(u8, s, {})) return .{};\n",
                zig_str_lit(st),
                state_enum_member(r, st)
            ));
        }
        out.push_str(&format!(
            "        return .{};\n    }}\n\n",
            state_enum_member(r, def)
        ));

        out.push_str("    pub fn parent(self: @This()) ?@This() {\n");
        let any_parent = r.state_parent_map.iter().any(|p| p.is_some());
        if any_parent {
            out.push_str("        return switch (self) {\n");
            for (si, p_opt) in r.state_parent_map.iter().enumerate() {
                if let Some(pi) = p_opt {
                    if let (Some(child_s), Some(parent_s)) = (r.states.get(si), r.states.get(*pi)) {
                        out.push_str(&format!(
                            "            .{} => .{},\n",
                            state_enum_member(r, child_s),
                            state_enum_member(r, parent_s)
                        ));
                    }
                }
            }
            out.push_str("            else => null,\n        };\n");
        } else {
            out.push_str("        _ = self;\n        return null;\n");
        }
        out.push_str(&format!(
            "    }}\n\n\
             \x20   pub fn matches(self: @This(), target: @This()) bool {{\n\
             \x20       var cur: ?@This() = self;\n\
             \x20       var steps: usize = 0;\n\
             \x20       while (cur) |st| : (steps += 1) {{\n\
             \x20           if (st == target) return true;\n\
             \x20           if (steps > {}) break;\n\
             \x20           cur = st.parent();\n\
             \x20       }}\n\
             \x20       return false;\n\
             \x20   }}\n}};\n\n",
            r.states.len()
        ));
    }

    out.push_str(&format!(
        "pub const {} = struct {{\n    id: []const u8 = \"\",\n",
        rp
    ));
    if !r.states.is_empty() {
        let def = r
            .initial_state
            .as_deref()
            .unwrap_or_else(|| r.states[0].as_str());
        out.push_str(&format!(
            "    state: {}State = .{},\n",
            rp,
            state_enum_member(r, def)
        ));
    }
    for rf in &rfields {
        let def = zig_zero_expr(spec, &rf.decl.ty, false);
        out.push_str(&format!(
            "    {}: {} = {},\n",
            rf.zig_field,
            zig_field_type(spec, r, &rf.decl.ty),
            def
        ));
    }
    out.push_str("    version: i64 = 1,\n\n");

    // PII-redacted formatter for log output (`format` ONLY — internal JSON serialization preserves all fields!)
    out.push_str("    pub fn format(self: @This(), w: *Io.Writer) Io.Writer.Error!void {\n");
    out.push_str(&format!(
        "        try w.print(\"{}{{{{ id={{s}}\", .{{self.id}});\n",
        rp
    ));
    if !r.states.is_empty() {
        out.push_str("        try w.print(\", state={s}\", .{self.state.asStr()});\n");
    }
    for rf in &rfields {
        let f = rf.decl;
        if f.is_pii {
            out.push_str(&format!(
                "        try w.writeAll(\", {}=[REDACTED]\");\n",
                f.name.replace('"', "\\\"")
            ));
        } else {
            let zf = &rf.zig_field;
            match &f.ty {
                ValueType::Int => out.push_str(&format!(
                    "        try w.print(\", {}={{d}}\", .{{self.{}}});\n",
                    f.name.replace('"', "\\\""),
                    zf
                )),
                ValueType::Bool => out.push_str(&format!(
                    "        try w.print(\", {}={{}}\", .{{self.{}}});\n",
                    f.name.replace('"', "\\\""),
                    zf
                )),
                ValueType::State { .. } => out.push_str(&format!(
                    "        try w.print(\", {}={{s}}\", .{{self.{}.asStr()}});\n",
                    f.name.replace('"', "\\\""),
                    zf
                )),
                _ => out.push_str(&format!(
                    "        try w.print(\", {}={{s}}\", .{{self.{}}});\n",
                    f.name.replace('"', "\\\""),
                    zf
                )),
            }
        }
    }
    out.push_str("        try w.writeAll(\" }\");\n    }\n\n");

    // In-memory `validate()` with checked `i128` arithmetic
    out.push_str("    pub fn validate(self: @This()) bool {\n");
    let mut rule_stmts = Vec::new();
    for rule in &spec.rules {
        if let ExprKind::Quant {
            is_forall: true,
            var_name,
            res_idx: Some(rr),
            body,
            ..
        } = &rule.body.kind
        {
            if *rr == ridx {
                if let Some(cond) = emit_rule_expr(body, var_name, r, ridx, "__ov", spec) {
                    rule_stmts.push(cond);
                }
            }
        }
    }
    if rule_stmts.is_empty() {
        out.push_str("        _ = self;\n        return true;\n    }\n\n");
    } else {
        out.push_str("        var __ov: bool = false;\n        _ = .{ &__ov };\n");
        for cond in rule_stmts {
            out.push_str(&format!(
                "        {{ const __rc = {}; if (__ov or !(__rc)) return false; }}\n",
                cond
            ));
        }
        out.push_str("        return true;\n    }\n\n");
    }

    // `fromRow(row: pg.Row)`
    out.push_str(
        "    pub fn fromRow(row: pg.Row) @This() {\n        return .{\n            .id = row.getStr(\"id\"),\n",
    );
    if !r.states.is_empty() {
        out.push_str(&format!(
            "            .state = {}State.fromDb(row.getStr(\"state\")),\n",
            rp
        ));
    }
    for rf in &rfields {
        let zf = &rf.zig_field;
        let col_lit = zig_str_lit(&rf.sql_col);
        match &rf.decl.ty {
            ValueType::Int => {
                out.push_str(&format!("            .{} = row.getInt({}),\n", zf, col_lit))
            }
            ValueType::Bool => {
                out.push_str(&format!("            .{} = row.getBool({}),\n", zf, col_lit))
            }
            ValueType::State { res_idx } => {
                let srp = res_type_ident(spec, &spec.resources[*res_idx].name);
                out.push_str(&format!(
                    "            .{} = {}State.fromDb(row.getStr({})),\n",
                    zf, srp, col_lit
                ));
            }
            _ => out.push_str(&format!("            .{} = row.getStr({}),\n", zf, col_lit)),
        }
    }
    out.push_str("            .version = row.getInt(\"version\"),\n        };\n    }\n\n");

    // `writeJson(self, w)` — includes ALL fields so inter-service `httpCall_*` & idempotency replay preserve full state!
    let pk_json_key = if has_user_id { "$pk" } else { "id" };
    let ver_json_key = if has_user_ver { "$version" } else { "version" };
    out.push_str(&format!(
        "    pub fn writeJson(self: @This(), w: *Io.Writer) Io.Writer.Error!void {{\n\
         \x20       try w.writeAll({});\n\
         \x20       try writeJsonStr(w, self.id);\n",
        zig_str_lit(&format!("{{{}", format!("{}:", json_quote(pk_json_key))))
    ));
    if !r.states.is_empty() {
        out.push_str(
            "        try w.writeAll(\",\\\"state\\\":\");\n\
             \x20       try writeJsonStr(w, self.state.asStr());\n",
        );
    }
    for rf in &rfields {
        let zf = &rf.zig_field;
        let key_prefix = format!(",{}:", json_quote(&rf.decl.name));
        out.push_str(&format!(
            "        try w.writeAll({});\n",
            zig_str_lit(&key_prefix)
        ));
        match &rf.decl.ty {
            ValueType::Int => {
                out.push_str(&format!("        try w.print(\"{{d}}\", .{{self.{}}});\n", zf))
            }
            ValueType::Bool => out.push_str(&format!(
                "        try w.writeAll(if (self.{}) \"true\" else \"false\");\n",
                zf
            )),
            ValueType::State { .. } => out.push_str(&format!(
                "        try writeJsonStr(w, self.{}.asStr());\n",
                zf
            )),
            _ => out.push_str(&format!("        try writeJsonStr(w, self.{});\n", zf)),
        }
    }
    out.push_str(&format!(
        "        try w.print(\",{}:{{d}}}}}}\", .{{self.version}});\n    }}\n\n",
        json_quote(ver_json_key).replace('"', "\\\"")
    ));

    // `fromJsonObj(arena, obj)` & `cloneToArena(arena, src)`
    out.push_str("    pub fn fromJsonObj(arena: Allocator, obj: std.json.ObjectMap) @This() {\n        var out: @This() = .{};\n");
    if has_user_id {
        out.push_str(
            "        if (obj.get(\"$pk\")) |v| if (v == .string) { out.id = arena.dupe(u8, v.string) catch \"\"; };\n",
        );
    } else {
        out.push_str(
            "        if (obj.get(\"id\")) |v| if (v == .string) { out.id = arena.dupe(u8, v.string) catch \"\"; };\n",
        );
    }
    if !r.states.is_empty() {
        out.push_str(&format!(
            "        if (obj.get(\"state\")) |v| if (v == .string) {{ out.state = {}State.fromDb(v.string); }};\n",
            rp
        ));
    }
    for rf in &rfields {
        let zf = &rf.zig_field;
        let jname = zig_str_lit(&rf.decl.name);
        match &rf.decl.ty {
            ValueType::Int => out.push_str(&format!(
                "        if (obj.get({})) |v| {{ if (v == .integer) out.{} = v.integer else if (v == .string) out.{} = std.fmt.parseInt(i64, v.string, 10) catch 0; }}\n",
                jname, zf, zf
            )),
            ValueType::Bool => out.push_str(&format!(
                "        if (obj.get({})) |v| if (v == .bool) {{ out.{} = v.bool; }};\n",
                jname, zf
            )),
            ValueType::State { res_idx } => {
                let srp = res_type_ident(spec, &spec.resources[*res_idx].name);
                out.push_str(&format!(
                    "        if (obj.get({})) |v| if (v == .string) {{ out.{} = {}State.fromDb(v.string); }};\n",
                    jname, zf, srp
                ));
            }
            _ => out.push_str(&format!(
                "        if (obj.get({})) |v| if (v == .string) {{ out.{} = arena.dupe(u8, v.string) catch \"\"; }};\n",
                jname, zf
            )),
        }
    }
    if has_user_ver {
        out.push_str(
            "        if (obj.get(\"$version\")) |v| if (v == .integer) { out.version = v.integer; };\n",
        );
    } else {
        out.push_str(
            "        if (obj.get(\"version\")) |v| if (v == .integer) { out.version = v.integer; };\n",
        );
    }
    out.push_str("        return out;\n    }\n\n");

    out.push_str(
        "    pub fn cloneToArena(arena: Allocator, src: @This()) @This() {\n\
         \x20       var out = src;\n\
         \x20       out.id = arena.dupe(u8, src.id) catch \"\";\n",
    );
    for rf in &rfields {
        if matches!(
            rf.decl.ty,
            ValueType::Key | ValueType::Actor | ValueType::Resource { .. } | ValueType::Unknown
        ) {
            let zf = &rf.zig_field;
            out.push_str(&format!(
                "        out.{} = arena.dupe(u8, src.{}) catch \"\";\n",
                zf, zf
            ));
        }
    }
    out.push_str("        return out;\n    }\n};\n\n");
}

fn emit_action_outcome_types(spec: &Spec, act: &ActionDecl, out: &mut String) {
    let ap = act_type_prefix(spec, &act.name);
    let outcomes = resolve_action_outcomes(act);
    out.push_str(&format!("pub const {}Outcome = enum(u16) {{\n", ap));
    for (idx_usize, (_cat, zm)) in outcomes.iter().enumerate() {
        out.push_str(&format!("    {} = {},\n", zm, idx_usize));
    }

    out.push_str(
        "\n    pub fn httpStatus(self: @This()) std.http.Status {\n        return switch (self) {\n",
    );
    for (c, zm) in &outcomes {
        let st = match c {
            ErrorCategory::Ok => ".ok",
            ErrorCategory::Unauthorized => ".forbidden",
            ErrorCategory::NotFound => ".not_found",
            ErrorCategory::ConcurrencyConflict | ErrorCategory::DuplicateRequest => ".conflict",
            ErrorCategory::InvalidState
            | ErrorCategory::RuleViolation
            | ErrorCategory::Fault(_) => ".unprocessable_entity",
            ErrorCategory::Timeout => ".gateway_timeout",
            ErrorCategory::ResourceUnavailable => ".service_unavailable",
        };
        out.push_str(&format!("            .{} => {},\n", zm, st));
    }
    out.push_str("        };\n    }\n\n    pub fn fromStr(s: []const u8) ?@This() {\n");
    for (c, zm) in &outcomes {
        let tag_str = zm
            .strip_prefix("@\"")
            .and_then(|inner| inner.strip_suffix('"'))
            .unwrap_or(zm.as_str());
        let raw_str = c.as_str();
        if tag_str == raw_str {
            out.push_str(&format!(
                "        if (std.mem.eql(u8, s, {})) return .{};\n",
                zig_str_lit(raw_str),
                zm
            ));
        } else {
            out.push_str(&format!(
                "        if (std.mem.eql(u8, s, {}) or std.mem.eql(u8, s, {})) return .{};\n",
                zig_str_lit(tag_str),
                zig_str_lit(raw_str),
                zm
            ));
        }
    }
    out.push_str("        return null;\n    }\n};\n\n");

    out.push_str(&format!(
        "pub const {}Result = struct {{\n    outcome: {}Outcome,\n",
        ap, ap
    ));
    if let Some(ref rt) = act.return_type {
        out.push_str(&format!(
            "    value: ?{} = null,\n",
            zig_value_type(spec, rt, true)
        ));
    }
    out.push_str("};\n\n");
}

fn emit_metrics_struct(spec: &Spec, out: &mut String) {
    out.push_str("pub const Metrics = struct {\n");
    out.push_str("    http_inflight: std.atomic.Value(i64) = .init(0),\n");
    out.push_str("    events_inflight: std.atomic.Value(i64) = .init(0),\n");
    out.push_str("    events_ok: std.atomic.Value(u64) = .init(0),\n");
    out.push_str("    events_err: std.atomic.Value(u64) = .init(0),\n");
    out.push_str("    outbox_published: std.atomic.Value(u64) = .init(0),\n");
    for act in &spec.actions {
        let asn = act_fn_slug(spec, &act.name);
        out.push_str(&format!(
            "    act_{}_ok: std.atomic.Value(u64) = .init(0),\n    act_{}_err: std.atomic.Value(u64) = .init(0),\n    act_{}_us_sum: std.atomic.Value(u64) = .init(0),\n",
            asn, asn, asn
        ));
    }
    out.push_str(
        "\n    pub fn renderPrometheus(self: *const Metrics, arena: Allocator) ![]const u8 {\n\
         \x20       var w: Io.Writer.Allocating = .init(arena);\n\
         \x20       try w.writer.print(\n\
         \x20           \"# TYPE http_requests_inflight gauge\\nhttp_requests_inflight {d}\\n\"\n\
         \x20           ++ \"# TYPE amqp_events_inflight gauge\\namqp_events_inflight {d}\\n\"\n\
         \x20           ++ \"# TYPE amqp_events_processed_total counter\\namqp_events_processed_total{{status=\\\"ok\\\"}} {d}\\namqp_events_processed_total{{status=\\\"err\\\"}} {d}\\n\"\n\
         \x20           ++ \"# TYPE outbox_events_published_total counter\\noutbox_events_published_total {d}\\n\"\n\
         \x20           ++ \"# TYPE bspec_action_requests_total counter\\n\"\n\
         \x20           ++ \"# TYPE bspec_action_duration_microseconds_sum counter\\n\",\n\
         \x20           .{\n\
         \x20               self.http_inflight.load(.monotonic),\n\
         \x20               self.events_inflight.load(.monotonic),\n\
         \x20               self.events_ok.load(.monotonic),\n\
         \x20               self.events_err.load(.monotonic),\n\
         \x20               self.outbox_published.load(.monotonic),\n\
         \x20           },\n\
         \x20       );\n",
    );
    for act in &spec.actions {
        let asn = act_fn_slug(spec, &act.name);
        let act_label = act.name.replace('\\', "\\\\").replace('"', "\\\"");
        out.push_str(&format!(
            "        try w.writer.print(\"bspec_action_requests_total{{{{action=\\\"{}\\\",status=\\\"ok\\\"}}}} {{d}}\\nbspec_action_requests_total{{{{action=\\\"{}\\\",status=\\\"err\\\"}}}} {{d}}\\nbspec_action_duration_microseconds_sum{{{{action=\\\"{}\\\"}}}} {{d}}\\n\", .{{ self.act_{}_ok.load(.monotonic), self.act_{}_err.load(.monotonic), self.act_{}_us_sum.load(.monotonic) }});\n",
            act_label, act_label, act_label, asn, asn, asn
        ));
    }
    out.push_str("        return w.written();\n    }\n};\n\n");
}

fn emit_runtime_struct(
    spec: &Spec,
    has_db_rules: bool,
    db_rule_exprs: &[&Expr],
    out: &mut String,
) {
    let has_events = !spec.events.is_empty();
    let n_res = spec.resources.len().max(1);
    out.push_str(&format!(
        "pub const ReadCache = struct {{\n\
         \x20   const NUM_SHARDS: usize = 16;\n\
         \x20   const MAX_PER_SHARD: usize = 256;\n\
         \x20   const Entry = struct {{ gen: u64, body: []u8 }};\n\
         \x20   const Shard = struct {{\n\
         \x20       mu: Io.Mutex = .init,\n\
         \x20       map: std.StringHashMapUnmanaged(Entry) = .empty,\n\
         \x20   }};\n\
         \x20   gpa: Allocator,\n\
         \x20   io: Io,\n\
         \x20   gens: [{n_res}]std.atomic.Value(u64),\n\
         \x20   shards: [NUM_SHARDS]Shard,\n\n\
         \x20   pub fn init(gpa: Allocator, io: Io) ReadCache {{\n\
         \x20       var gens: [{n_res}]std.atomic.Value(u64) = undefined;\n\
         \x20       for (&gens) |*g| g.* = .init(1);\n\
         \x20       var shards: [NUM_SHARDS]Shard = undefined;\n\
         \x20       for (&shards) |*s| s.* = .{{}};\n\
         \x20       return .{{ .gpa = gpa, .io = io, .gens = gens, .shards = shards }};\n\
         \x20   }}\n\n\
         \x20   pub fn deinit(self: *ReadCache) void {{\n\
         \x20       for (&self.shards) |*s| {{\n\
         \x20           var it = s.map.iterator();\n\
         \x20           while (it.next()) |kv| {{\n\
         \x20               self.gpa.free(kv.key_ptr.*);\n\
         \x20               self.gpa.free(kv.value_ptr.body);\n\
         \x20           }}\n\
         \x20           s.map.deinit(self.gpa);\n\
         \x20       }}\n\
         \x20   }}\n\n\
         \x20   pub fn gen(self: *ReadCache, ridx: usize) u64 {{\n\
         \x20       if (ridx >= self.gens.len) return 0;\n\
         \x20       return self.gens[ridx].load(.acquire);\n\
         \x20   }}\n\n\
         \x20   pub fn invalidate(self: *ReadCache, ridx: usize) void {{\n\
         \x20       if (ridx >= self.gens.len) return;\n\
         \x20       _ = self.gens[ridx].fetchAdd(1, .release);\n\
         \x20   }}\n\n\
         \x20   pub fn get(self: *ReadCache, ridx: usize, key: []const u8, arena: Allocator) ?[]const u8 {{\n\
         \x20       if (ridx >= self.gens.len) return null;\n\
         \x20       const cur_gen = self.gens[ridx].load(.acquire);\n\
         \x20       const idx: usize = @intCast(std.hash.Wyhash.hash(0, key) & (NUM_SHARDS - 1));\n\
         \x20       const sh = &self.shards[idx];\n\
         \x20       sh.mu.lockUncancelable(self.io);\n\
         \x20       defer sh.mu.unlock(self.io);\n\
         \x20       if (sh.map.get(key)) |ent| {{\n\
         \x20           if (ent.gen == cur_gen) {{\n\
         \x20               return arena.dupe(u8, ent.body) catch null;\n\
         \x20           }}\n\
         \x20       }}\n\
         \x20       return null;\n\
         \x20   }}\n\n\
         \x20   pub fn put(self: *ReadCache, ridx: usize, key: []const u8, body: []const u8, expected_gen: u64) void {{\n\
         \x20       if (ridx >= self.gens.len) return;\n\
         \x20       if (self.gens[ridx].load(.acquire) != expected_gen) return;\n\
         \x20       const idx: usize = @intCast(std.hash.Wyhash.hash(0, key) & (NUM_SHARDS - 1));\n\
         \x20       const sh = &self.shards[idx];\n\
         \x20       sh.mu.lockUncancelable(self.io);\n\
         \x20       defer sh.mu.unlock(self.io);\n\
         \x20       if (self.gens[ridx].load(.acquire) != expected_gen) return;\n\
         \x20       if (sh.map.getPtr(key)) |ent| {{\n\
         \x20           const dup_b = self.gpa.dupe(u8, body) catch return;\n\
         \x20           self.gpa.free(ent.body);\n\
         \x20           ent.body = dup_b;\n\
         \x20           ent.gen = expected_gen;\n\
         \x20           return;\n\
         \x20       }}\n\
         \x20       if (sh.map.count() >= MAX_PER_SHARD) {{\n\
         \x20           var it = sh.map.iterator();\n\
         \x20           while (it.next()) |kv| {{\n\
         \x20               self.gpa.free(kv.key_ptr.*);\n\
         \x20               self.gpa.free(kv.value_ptr.body);\n\
         \x20           }}\n\
         \x20           sh.map.clearRetainingCapacity();\n\
         \x20       }}\n\
         \x20       const dup_k = self.gpa.dupe(u8, key) catch return;\n\
         \x20       const dup_b = self.gpa.dupe(u8, body) catch {{\n\
         \x20           self.gpa.free(dup_k);\n\
         \x20           return;\n\
         \x20       }};\n\
         \x20       sh.map.put(self.gpa, dup_k, .{{ .gen = expected_gen, .body = dup_b }}) catch {{\n\
         \x20           self.gpa.free(dup_k);\n\
         \x20           self.gpa.free(dup_b);\n\
         \x20       }};\n\
         \x20   }}\n\
         }};\n\n\
         pub const Runtime = struct {{\n\
         \x20   gpa: Allocator,\n\
         \x20   io: Io,\n\
         \x20   pg_pool: pg.PgPool,\n\
         \x20   amqp_client: amqp.AmqpClient,\n\
         \x20   http_client: std.http.Client,\n\
         \x20   read_cache: ReadCache,\n",
        n_res = n_res
    ));
    out.push_str(
        "    urls: SystemUrls,\n\
         \x20   oidc_verifier: oidc.OidcVerifier,\n\
         \x20   internal_token: ?[]const u8 = null,\n\
         \x20   metrics: Metrics = .{},\n\
         \x20   draining: std.atomic.Value(bool) = .init(false),\n\
         \x20   otlp_endpoint: ?[]const u8 = null,\n\
         \x20   otlp_inflight: std.atomic.Value(usize) = .init(0),\n\
         \x20   bg_group: Io.Group = .init,\n",
    );
    if has_events {
        out.push_str(
            "    event_state: *EventRuntimeState,\n\
             \x20   consumer_sessions: []ConsumerSession = &.{},\n",
        );
    }
    out.push_str(
        "\n    pub fn init(gpa: Allocator, io: Io, db_url: []const u8, amqp_url: []const u8, amqp_exchange: []const u8, urls: SystemUrls, oidc_cfg: oidc.OidcConfig, otlp_ep: ?[]const u8, internal_token: ?[]const u8) Runtime {\n\
         \x20       const norm_itok: ?[]const u8 = if (internal_token) |t| (if (t.len > 0) t else null) else null;\n",
    );
    if has_events {
        out.push_str(
            "        const ev_state = gpa.create(EventRuntimeState) catch @panic(\"OOM\");\n\
             \x20       ev_state.* = .{};\n\
             \x20       ev_state.job_q = .init(&ev_state.job_buf);\n\
             \x20       const sessions = gpa.alloc(ConsumerSession, SPEC_EVENT_QUEUES.len) catch @panic(\"OOM\");\n\
             \x20       for (sessions) |*s| {\n\
             \x20           s.* = .{};\n\
             \x20           s.ack_q = .init(&s.ack_buf);\n\
             \x20       }\n",
        );
    }
    out.push_str(
        "        return .{\n\
         \x20           .gpa = gpa,\n\
         \x20           .io = io,\n\
         \x20           .pg_pool = pg.PgPool.init(gpa, io, db_url, 64),\n\
         \x20           .amqp_client = amqp.AmqpClient.init(gpa, io, amqp_url, amqp_exchange, SPEC_EVENT_QUEUES),\n\
         \x20           .http_client = .{ .allocator = gpa, .io = io },\n\
         \x20           .read_cache = ReadCache.init(gpa, io),\n\
         \x20           .urls = urls,\n\
         \x20           .oidc_verifier = oidc.OidcVerifier.init(gpa, io, oidc_cfg),\n\
         \x20           .internal_token = norm_itok,\n\
         \x20           .otlp_endpoint = otlp_ep,\n",
    );
    if has_events {
        out.push_str(
            "            .event_state = ev_state,\n\
             \x20           .consumer_sessions = sessions,\n",
        );
    }
    out.push_str(
        "        };\n\
         \x20   }\n\n\
         \x20   pub fn beginDrain(self: *Runtime) void {\n\
         \x20       self.draining.store(true, .release);\n",
    );
    if has_events {
        out.push_str("        self.event_state.job_q.close(self.io);\n");
    }
    out.push_str(
        "    }\n\n\
         \x20   pub fn deinit(self: *Runtime) void {\n\
         \x20       self.beginDrain();\n\
         \x20       self.bg_group.cancel(self.io);\n",
    );
    if has_events {
        out.push_str(
            "        var leftover: [16]EventJob = undefined;\n\
             \x20       while (true) {\n\
             \x20           const n = self.event_state.job_q.getUncancelable(self.io, &leftover, 0) catch break;\n\
             \x20           if (n == 0) break;\n\
             \x20           for (leftover[0..n]) |job| {\n\
             \x20               self.gpa.free(job.body);\n\
             \x20               if (job.traceparent) |tp| self.gpa.free(tp);\n\
             \x20           }\n\
             \x20       }\n\
             \x20       self.gpa.destroy(self.event_state);\n\
             \x20       if (self.consumer_sessions.len > 0) self.gpa.free(self.consumer_sessions);\n",
        );
    }
    out.push_str(
        "        self.read_cache.deinit();\n\
         \x20       self.oidc_verifier.deinit();\n\
         \x20       self.amqp_client.deinit();\n\
         \x20       self.pg_pool.deinit();\n\
         \x20       self.http_client.deinit();\n\
         \x20   }\n\n\
         \x20   pub fn isReady(self: *Runtime) bool {\n\
         \x20       if (self.draining.load(.acquire)) return false;\n",
    );
    if has_events {
        out.push_str("        if (!self.amqp_client.isConnected()) return false;\n");
    }
    out.push_str(
        "        return self.pg_pool.ping();\n\
         \x20   }\n\n\
         \x20   pub fn setupAmqp(self: *Runtime) !void {\n\
         \x20       try self.amqp_client.connectAndSetup(SPEC_EVENT_QUEUES);\n\
         \x20   }\n\n\
         \x20   /// Non-blocking OTLP HTTP/JSON span export bounded to 16 concurrent exports.\n\
         \x20   pub fn emitOtelSpan(self: *Runtime, tc: TraceCtx, name: []const u8, start_ns: u64, end_ns: u64, status_code: u16) void {\n\
         \x20       const ep = self.otlp_endpoint orelse return;\n\
         \x20       if (self.draining.load(.acquire)) return;\n\
         \x20       const prev = self.otlp_inflight.fetchAdd(1, .monotonic);\n\
         \x20       if (prev >= 16) {\n\
         \x20           _ = self.otlp_inflight.fetchSub(1, .monotonic);\n\
         \x20           return;\n\
         \x20       }\n\
         \x20       const span_copy = self.gpa.dupe(u8, name) catch {\n\
         \x20           _ = self.otlp_inflight.fetchSub(1, .monotonic);\n\
         \x20           return;\n\
         \x20       };\n\
         \x20       self.bg_group.concurrent(self.io, struct {\n\
         \x20           fn send(rt: *Runtime, endpoint: []const u8, t: TraceCtx, span_name: []u8, s_ns: u64, e_ns: u64, code: u16) void {\n\
         \x20               defer _ = rt.otlp_inflight.fetchSub(1, .monotonic);\n\
         \x20               defer rt.gpa.free(span_name);\n\
         \x20               var ar = std.heap.ArenaAllocator.init(rt.gpa);\n\
         \x20               defer ar.deinit();\n\
         \x20               const a = ar.allocator();\n\
         \x20               const url = std.fmt.allocPrint(a, \"{s}/v1/traces\", .{std.mem.trimEnd(u8, endpoint, \"/\")}) catch return;\n\
         \x20               var bw: Io.Writer.Allocating = .init(a);\n\
         \x20               bw.writer.writeAll(\"{\\\"resourceSpans\\\":[{\\\"resource\\\":{\\\"attributes\\\":[{\\\"key\\\":\\\"service.name\\\",\\\"value\\\":{\\\"stringValue\\\":\") catch return;\n\
         \x20               writeJsonStr(&bw.writer, SERVICE_NAME) catch return;\n\
         \x20               bw.writer.print(\"}}]}},\\\"scopeSpans\\\":[{{\\\"spans\\\":[{{\\\"traceId\\\":\\\"{s}\\\",\\\"spanId\\\":\\\"{s}\\\",\\\"name\\\":\", .{ &t.trace_id, &t.span_id }) catch return;\n\
         \x20               writeJsonStr(&bw.writer, span_name) catch return;\n\
         \x20               bw.writer.print(\",\\\"kind\\\":2,\\\"startTimeUnixNano\\\":\\\"{d}\\\",\\\"endTimeUnixNano\\\":\\\"{d}\\\",\\\"attributes\\\":[{{\\\"key\\\":\\\"http.status_code\\\",\\\"value\\\":{{\\\"intValue\\\":\\\"{d}\\\"}}}}]}}]}}]}}]}}\", .{ s_ns, e_ns, code }) catch return;\n\
         \x20               _ = fetchWithTimeout(a, &rt.http_client, .POST, url, bw.written(), &.{}, null, 3_000) catch {};\n\
         \x20           }\n\
         \x20       }.send, .{ self, ep, tc, span_copy, start_ns, end_ns, status_code }) catch {\n\
         \x20           self.gpa.free(span_copy);\n\
         \x20           _ = self.otlp_inflight.fetchSub(1, .monotonic);\n\
         \x20       };\n\
         \x20   }\n\n\
         \x20   pub fn genResourceId(self: *Runtime, arena: Allocator, prefix: []const u8) Allocator.Error![]const u8 {\n\
         \x20       var rand_bytes: [16]u8 = undefined;\n\
         \x20       self.io.random(&rand_bytes);\n\
         \x20       var hex_buf: [32]u8 = undefined;\n\
         \x20       for (rand_bytes, 0..) |b, idx| {\n\
         \x20           hex_buf[idx * 2] = HEX[b >> 4];\n\
         \x20           hex_buf[idx * 2 + 1] = HEX[b & 0xf];\n\
         \x20       }\n\
         \x20       return std.fmt.allocPrint(arena, \"{s}-{s}\", .{ prefix, &hex_buf });\n\
         \x20   }\n\n\
         \x20   /// Checks group membership safely: human callers (`!caller_is_system`) NEVER inherit `systemGroups`\n\
         \x20   /// even if their JWT `sub` happens to match a declared `system` name.\n\
         \x20   pub fn checkGroup(_: *Runtime, target_actor: []const u8, caller_actor: []const u8, caller_is_system: bool, want: Group, caller_jwt_groups: []const Group) bool {\n\
         \x20       if (caller_actor.len > 0 and std.mem.eql(u8, target_actor, caller_actor)) {\n\
         \x20           if (caller_is_system) {\n\
         \x20               for (systemGroups(target_actor)) |g| {\n\
         \x20                   if (g.implies(want)) return true;\n\
         \x20               }\n\
         \x20               return false;\n\
         \x20           }\n\
         \x20           for (caller_jwt_groups) |g| {\n\
         \x20               if (g.implies(want)) return true;\n\
         \x20           }\n\
         \x20           return false;\n\
         \x20       }\n\
         \x20       if (isDeclaredSystem(target_actor)) {\n\
         \x20           for (systemGroups(target_actor)) |g| {\n\
         \x20               if (g.implies(want)) return true;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       return false;\n\
         \x20   }\n\n\
         \x20   pub fn evalSqlBool(self: *Runtime, arena: Allocator, tx_conn: ?*pg.PgConn, sql: [:0]const u8, params: []const ?[]const u8) pg.PgError!bool {\n\
         \x20       if (tx_conn) |c| {\n\
         \x20           const res = try c.query(arena, sql, params);\n\
         \x20           return res.rows.len > 0 and res.rows[0].getIdxBool(0);\n\
         \x20       }\n\
         \x20       const conn = try self.pg_pool.acquire();\n\
         \x20       defer self.pg_pool.release(conn);\n\
         \x20       const res = try conn.query(arena, sql, params);\n\
         \x20       return res.rows.len > 0 and res.rows[0].getIdxBool(0);\n\
         \x20   }\n\n\
         \x20   pub fn claimIdempotency(self: *Runtime, arena: Allocator, pinned_conn: ?*pg.PgConn, scope: []const u8, ik: []const u8) pg.PgError!IdempClaim {\n\
         \x20       const opt_c: ?*pg.PgConn = if (pinned_conn == null) try self.pg_pool.acquire() else null;\n\
         \x20       defer if (opt_c) |c| self.pg_pool.release(c);\n\
         \x20       const conn = pinned_conn orelse opt_c.?;\n\
         \x20       const ins = try conn.query(arena, \"INSERT INTO \\\"idempotency_keys\\\" (\\\"scope_name\\\", \\\"idem_key\\\", \\\"status\\\", \\\"outcome\\\", \\\"value_json\\\", \\\"created_at\\\") VALUES ($1, $2, 'inflight', '', NULL, NOW()) ON CONFLICT (\\\"scope_name\\\", \\\"idem_key\\\") DO UPDATE SET \\\"status\\\" = 'inflight', \\\"outcome\\\" = '', \\\"value_json\\\" = NULL, \\\"created_at\\\" = NOW() WHERE \\\"idempotency_keys\\\".\\\"status\\\" = 'inflight' AND \\\"idempotency_keys\\\".\\\"created_at\\\" < NOW() - INTERVAL '5 minutes' RETURNING 1\", &.{ scope, ik });\n\
         \x20       if (ins.rows.len > 0) return .claimed;\n\
         \x20       const sel = try conn.query(arena, \"SELECT \\\"status\\\", \\\"outcome\\\", \\\"value_json\\\" FROM \\\"idempotency_keys\\\" WHERE \\\"scope_name\\\" = $1 AND \\\"idem_key\\\" = $2\", &.{ scope, ik });\n\
         \x20       if (sel.rows.len > 0) {\n\
         \x20           const row = sel.rows[0];\n\
         \x20           if (std.mem.eql(u8, row.getIdxStr(0), \"done\")) {\n\
         \x20               return .{ .done = .{\n\
         \x20                   .outcome = row.getIdxStr(1),\n\
         \x20                   .value_json = if (row.vals.len > 2) row.vals[2] else null,\n\
         \x20               } };\n\
         \x20           }\n\
         \x20       }\n\
         \x20       return .inflight;\n\
         \x20   }\n\n\
         \x20   pub fn releaseIdempotency(self: *Runtime, arena: Allocator, pinned_conn: ?*pg.PgConn, scope: []const u8, ik: []const u8) void {\n\
         \x20       const opt_c: ?*pg.PgConn = if (pinned_conn == null) (self.pg_pool.acquire() catch return) else null;\n\
         \x20       defer if (opt_c) |c| self.pg_pool.release(c);\n\
         \x20       const conn = pinned_conn orelse opt_c.?;\n\
         \x20       _ = conn.query(arena, \"DELETE FROM \\\"idempotency_keys\\\" WHERE \\\"scope_name\\\" = $1 AND \\\"idem_key\\\" = $2\", &.{ scope, ik }) catch {};\n\
         \x20   }\n\n\
         \x20   pub fn completeIdempotency(self: *Runtime, arena: Allocator, pinned_conn: ?*pg.PgConn, scope: []const u8, ik: []const u8, outcome_name: []const u8, value_json: ?[]const u8) void {\n\
         \x20       const opt_c: ?*pg.PgConn = if (pinned_conn == null) (self.pg_pool.acquire() catch return) else null;\n\
         \x20       defer if (opt_c) |c| self.pg_pool.release(c);\n\
         \x20       const conn = pinned_conn orelse opt_c.?;\n\
         \x20       _ = conn.query(arena, \"UPDATE \\\"idempotency_keys\\\" SET \\\"status\\\" = 'done', \\\"outcome\\\" = $3, \\\"value_json\\\" = $4 WHERE \\\"scope_name\\\" = $1 AND \\\"idem_key\\\" = $2\", &.{ scope, ik, outcome_name, value_json }) catch {};\n\
         \x20   }\n\n\
         \x20   pub fn acquireAdvisoryLock(self: *Runtime, arena: Allocator, lock_key: []const u8) ?*pg.PgConn {\n\
         \x20       const conn = self.pg_pool.acquire() catch return null;\n\
         \x20       _ = conn.query(arena, \"SELECT pg_advisory_lock(hashtextextended($1, 0))\", &.{lock_key}) catch {\n\
         \x20           // Mark `broken` before releasing so post-exec OOM closes the backend session\n\
         \x20           // rather than pooling a connection that may already hold the advisory lock.\n\
         \x20           conn.broken = true;\n\
         \x20           self.pg_pool.release(conn);\n\
         \x20           return null;\n\
         \x20       };\n\
         \x20       return conn;\n\
         \x20   }\n\n\
         \x20   pub fn releaseAdvisoryLock(self: *Runtime, arena: Allocator, conn: *pg.PgConn, lock_key: []const u8) void {\n\
         \x20       conn.ensureIdle();\n\
         \x20       _ = conn.query(arena, \"SELECT pg_advisory_unlock(hashtextextended($1, 0))\", &.{lock_key}) catch {\n\
         \x20           conn.broken = true;\n\
         \x20       };\n\
         \x20       self.pg_pool.release(conn);\n\
         \x20   }\n\n",
    );

    if has_db_rules {
        out.push_str(
            "    pub fn validateDbRules(self: *Runtime, arena: Allocator, tx_conn: *pg.PgConn, actor: []const u8, caller_is_system: bool, jwt_groups: []const Group) pg.PgError!bool {\n\
             \x20       var __ov: bool = false;\n\
             \x20       _ = .{ &self, arena, tx_conn, actor, caller_is_system, jwt_groups, &__ov };\n",
        );
        let rctx = ExprCtx {
            vars: &[],
            tx_conn_expr: "tx_conn",
            caller_actor_expr: "actor",
            caller_is_system_expr: "caller_is_system",
            jwt_groups_expr: "jwt_groups",
            ov_var: Some("__ov"),
            eval_err_var: None,
            use_zig_try: true,
        };
        for re in db_rule_exprs {
            let cond = emit_bool_expr(re, &rctx, spec);
            out.push_str(&format!(
                "        {{ const __rc = {}; if (__ov or !(__rc)) return false; }}\n",
                cond
            ));
        }
        out.push_str("        return true;\n    }\n\n");
    }

    // Resource loaders (`load_<tbl>`) for arbitrary-depth `ref` chains (`a.b.val`, `return a.b`, `call F(a.b)`)
    for r in &spec.resources {
        let slug = res_sql_table(spec, &r.name);
        let tbl_zig = res_sql_zig_quote(spec, &r.name);
        let rp = res_type_ident(spec, &r.name);
        out.push_str(&format!(
            "    pub fn load_{}(self: *Runtime, arena: Allocator, active_conn: ?*pg.PgConn, id: []const u8) TxFail!{} {{\n\
             \x20       if (id.len == 0) return TxFail.NotFound;\n\
             \x20       if (active_conn) |c| {{\n\
             \x20           const q = c.query(arena, \"SELECT * FROM {} WHERE \\\"id\\\" = $1\", &.{{id}}) catch return TxFail.Db;\n\
             \x20           if (q.rows.len == 0) return TxFail.NotFound;\n\
             \x20           return {}.fromRow(q.rows[0]);\n\
             \x20       }}\n\
             \x20       const conn = self.pg_pool.acquire() catch return TxFail.Db;\n\
             \x20       defer self.pg_pool.release(conn);\n\
             \x20       const q = conn.query(arena, \"SELECT * FROM {} WHERE \\\"id\\\" = $1\", &.{{id}}) catch return TxFail.Db;\n\
             \x20       if (q.rows.len == 0) return TxFail.NotFound;\n\
             \x20       return {}.fromRow(q.rows[0]);\n\
             \x20   }}\n\n",
            slug, rp, tbl_zig, rp, tbl_zig, rp
        ));
    }

    // Relation checks (reusing `tx_conn` / `__pinned_conn` when non-null)
    for rel in &spec.relations {
        let rsn = rel_fn_slug(spec, &rel.name);
        let rel_tbl_raw = cap_pg_ident(&format!("rel_{}", rsn));
        let tbl = format!("\\\"{}\\\"", rel_tbl_raw);
        out.push_str(&format!(
            "    pub fn checkRel_{}(self: *Runtime, arena: Allocator, tx_conn: ?*pg.PgConn, a0: []const u8, a1: []const u8) pg.PgError!bool {{\n\
             \x20       if (tx_conn) |c| {{\n\
             \x20           const res = try c.query(arena, \"SELECT 1 FROM {} WHERE \\\"left_id\\\" = $1 AND \\\"right_id\\\" = $2\", &.{{ a0, a1 }});\n\
             \x20           return res.rows.len > 0;\n\
             \x20       }}\n\
             \x20       const conn = try self.pg_pool.acquire();\n\
             \x20       defer self.pg_pool.release(conn);\n\
             \x20       const res = try conn.query(arena, \"SELECT 1 FROM {} WHERE \\\"left_id\\\" = $1 AND \\\"right_id\\\" = $2\", &.{{ a0, a1 }});\n\
             \x20       return res.rows.len > 0;\n\
             \x20   }}\n\n",
            rsn, tbl, tbl
        ));
    }

    // Downstream HTTP calls (`httpCall_*`)
    for act in &spec.actions {
        emit_http_call_method(spec, act, out);
    }

    // Compiled Actions (`action_*`)
    for act in &spec.actions {
        emit_zig_action(spec, has_db_rules, act, out);
    }

    // Outbox relay + Event handlers + cancelable AMQP consumers
    if has_events {
        emit_outbox_and_event_runtime(spec, has_db_rules, out);
    }

    // HTTP Request Router (`handleHttp`)
    emit_zig_http_router(spec, out);

    out.push_str("};\n\n");
}

fn emit_http_call_method(spec: &Spec, act: &ActionDecl, out: &mut String) {
    let asn = act_fn_slug(spec, &act.name);
    let ap = act_type_prefix(spec, &act.name);
    let sys_field = act
        .system_idx
        .map(|si| sys_url_field(spec, &spec.systems[si].name))
        .unwrap_or_else(|| "default_base".to_string());

    let mut params_sig = vec![
        "self: *Runtime".to_string(),
        "arena: Allocator".to_string(),
        "tc: *const TraceCtx".to_string(),
        "caller_sys: []const u8".to_string(),
    ];
    let mut param_vars = Vec::new();
    for (pi, p) in act.params.iter().enumerate() {
        let pn = format!("p_{}_{}", pi, to_snake_raw(&p.name));
        params_sig.push(format!("{}: {}", pn, zig_param_type(spec, &p.ty, false)));
        param_vars.push((&p.name, pn, &p.ty));
    }

    out.push_str(&format!(
        "    pub fn httpCall_{}({}) {}Result {{\n",
        asn,
        params_sig.join(", "),
        ap
    ));
    let mut discards = vec![
        "&self".to_string(),
        "arena".to_string(),
        "tc".to_string(),
        "caller_sys".to_string(),
    ];
    for (_, pn, _) in &param_vars {
        discards.push(pn.clone());
    }
    out.push_str(&format!("        _ = .{{ {} }};\n", discards.join(", ")));

    let res_unavail_m = outcome_enum_member(act, "ResourceUnavailable");
    let timeout_m = outcome_enum_member(act, "Timeout");
    let unauth_m = outcome_enum_member(act, "Unauthorized");
    let nf_m = outcome_enum_member(act, "NotFound");
    let cc_m = outcome_enum_member(act, "ConcurrencyConflict");
    let ok_m = outcome_enum_member(act, "Ok");

    let http_method = act.http_method.as_deref().unwrap_or("POST");
    let http_path = act.http_path.as_deref().unwrap_or("");
    let zig_method = match http_method {
        "GET" => ".GET",
        "PUT" => ".PUT",
        "PATCH" => ".PATCH",
        "DELETE" => ".DELETE",
        _ => ".POST",
    };
    let has_body = matches!(http_method, "POST" | "PUT" | "PATCH");
    let timeout_ms = act.timeout_ms.unwrap_or(5_000).max(1);

    let mut used_in_path = HashSet::new();
    out.push_str(&format!(
        "        var __url_w: Io.Writer.Allocating = .init(arena);\n\
         \x20       __url_w.writer.writeAll(std.mem.trimEnd(u8, self.urls.{}, \"/\")) catch return .{{ .outcome = .{} }};\n",
        sys_field, res_unavail_m
    ));
    if !http_path.is_empty() {
        let mut rest = http_path;
        while let Some(open) = rest.find('{') {
            let prefix = &rest[..open];
            if !prefix.is_empty() {
                out.push_str(&format!(
                    "        __url_w.writer.writeAll({}) catch return .{{ .outcome = .{} }};\n",
                    zig_str_lit(prefix),
                    res_unavail_m
                ));
            }
            if let Some(close) = rest[open..].find('}') {
                let pname = &rest[open + 1..open + close];
                if let Some((_, pn, pty)) = param_vars.iter().find(|(n, _, _)| **n == pname) {
                    used_in_path.insert(pname.to_string());
                    match pty {
                        ValueType::Int => out.push_str(&format!(
                            "        __url_w.writer.print(\"{{d}}\", .{{ {} }}) catch return .{{ .outcome = .{} }};\n",
                            pn, res_unavail_m
                        )),
                        ValueType::Bool => out.push_str(&format!(
                            "        __url_w.writer.writeAll(if ({}) \"true\" else \"false\") catch return .{{ .outcome = .{} }};\n",
                            pn, res_unavail_m
                        )),
                        ValueType::Resource { .. } => out.push_str(&format!(
                            "        writeUrlPathSeg(&__url_w.writer, {}.id) catch return .{{ .outcome = .{} }};\n",
                            pn, res_unavail_m
                        )),
                        ValueType::State { .. } => out.push_str(&format!(
                            "        writeUrlPathSeg(&__url_w.writer, {}.asStr()) catch return .{{ .outcome = .{} }};\n",
                            pn, res_unavail_m
                        )),
                        _ => out.push_str(&format!(
                            "        writeUrlPathSeg(&__url_w.writer, {}) catch return .{{ .outcome = .{} }};\n",
                            pn, res_unavail_m
                        )),
                    }
                } else {
                    out.push_str(&format!(
                        "        __url_w.writer.writeAll({}) catch return .{{ .outcome = .{} }};\n",
                        zig_str_lit(pname),
                        res_unavail_m
                    ));
                }
                rest = &rest[open + close + 1..];
            } else {
                break;
            }
        }
        if !rest.is_empty() {
            out.push_str(&format!(
                "        __url_w.writer.writeAll({}) catch return .{{ .outcome = .{} }};\n",
                zig_str_lit(rest),
                res_unavail_m
            ));
        }
        if !has_body {
            let mut qidx = 0usize;
            for (pname, pn, pty) in &param_vars {
                if used_in_path.contains(*pname) {
                    continue;
                }
                let sep = if qidx == 0 { "?" } else { "&" };
                qidx += 1;
                out.push_str(&format!(
                    "        __url_w.writer.writeAll({}) catch return .{{ .outcome = .{} }};\n\
                     \x20       writeUrlPathSeg(&__url_w.writer, {}) catch return .{{ .outcome = .{} }};\n\
                     \x20       __url_w.writer.writeByte('=') catch return .{{ .outcome = .{} }};\n",
                    zig_str_lit(sep),
                    res_unavail_m,
                    zig_str_lit(pname),
                    res_unavail_m,
                    res_unavail_m
                ));
                match pty {
                    ValueType::Int => out.push_str(&format!(
                        "        __url_w.writer.print(\"{{d}}\", .{{ {} }}) catch return .{{ .outcome = .{} }};\n",
                        pn, res_unavail_m
                    )),
                    ValueType::Bool => out.push_str(&format!(
                        "        __url_w.writer.writeAll(if ({}) \"true\" else \"false\") catch return .{{ .outcome = .{} }};\n",
                        pn, res_unavail_m
                    )),
                    ValueType::Resource { .. } => out.push_str(&format!(
                        "        writeUrlPathSeg(&__url_w.writer, {}.id) catch return .{{ .outcome = .{} }};\n",
                        pn, res_unavail_m
                    )),
                    ValueType::State { .. } => out.push_str(&format!(
                        "        writeUrlPathSeg(&__url_w.writer, {}.asStr()) catch return .{{ .outcome = .{} }};\n",
                        pn, res_unavail_m
                    )),
                    _ => out.push_str(&format!(
                        "        writeUrlPathSeg(&__url_w.writer, {}) catch return .{{ .outcome = .{} }};\n",
                        pn, res_unavail_m
                    )),
                }
            }
        }
    } else {
        out.push_str(&format!(
            "        __url_w.writer.writeAll({}) catch return .{{ .outcome = .{} }};\n",
            zig_str_lit(&format!("/actions/{}", act.name)),
            res_unavail_m
        ));
    }
    out.push_str("        const url = __url_w.written();\n");

    if has_body {
        out.push_str("        var pw: Io.Writer.Allocating = .init(arena);\n");
        out.push_str(&format!(
            "        pw.writer.writeByte('{{') catch return .{{ .outcome = .{} }};\n",
            res_unavail_m
        ));
        for (pi, (pname, pn, pty)) in param_vars.iter().enumerate() {
            if pi > 0 {
                out.push_str(&format!(
                    "        pw.writer.writeByte(',') catch return .{{ .outcome = .{} }};\n",
                    res_unavail_m
                ));
            }
            out.push_str(&format!(
                "        writeJsonStr(&pw.writer, {}) catch return .{{ .outcome = .{} }};\n\
                 \x20       pw.writer.writeByte(':') catch return .{{ .outcome = .{} }};\n",
                zig_str_lit(pname),
                res_unavail_m,
                res_unavail_m
            ));
            match pty {
                ValueType::Int => out.push_str(&format!(
                    "        pw.writer.print(\"{{d}}\", .{{ {} }}) catch return .{{ .outcome = .{} }};\n",
                    pn, res_unavail_m
                )),
                ValueType::Bool => out.push_str(&format!(
                    "        pw.writer.writeAll(if ({}) \"true\" else \"false\") catch return .{{ .outcome = .{} }};\n",
                    pn, res_unavail_m
                )),
                ValueType::Resource { .. } => out.push_str(&format!(
                    "        writeJsonStr(&pw.writer, {}.id) catch return .{{ .outcome = .{} }};\n",
                    pn, res_unavail_m
                )),
                ValueType::State { .. } => out.push_str(&format!(
                    "        writeJsonStr(&pw.writer, {}.asStr()) catch return .{{ .outcome = .{} }};\n",
                    pn, res_unavail_m
                )),
                _ => out.push_str(&format!(
                    "        writeJsonStr(&pw.writer, {}) catch return .{{ .outcome = .{} }};\n",
                    pn, res_unavail_m
                )),
            }
        }
        out.push_str(&format!(
            "        pw.writer.writeByte('}}') catch return .{{ .outcome = .{} }};\n\
             \x20       const payload: ?[]const u8 = pw.written();\n",
            res_unavail_m
        ));
    } else {
        out.push_str("        const payload: ?[]const u8 = null;\n");
    }

    let first_fault = act.branches.iter().find_map(|b| match &b.category {
        ErrorCategory::Fault(_) => Some(outcome_enum_member(act, b.category.as_str())),
        _ => None,
    });
    let fault_outcome = first_fault.unwrap_or_else(|| outcome_enum_member(act, "RuleViolation"));

    out.push_str(&format!(
        "        const resp_cap = arena.alloc(u8, 1024 * 1024) catch return .{{ .outcome = .{} }};\n\
         \x20       var resp_w = Io.Writer.fixed(resp_cap);\n\
         \x20       var hdr_buf: [3]std.http.Header = undefined;\n\
         \x20       var hdr_len: usize = 0;\n\
         \x20       hdr_buf[hdr_len] = .{{ .name = \"traceparent\", .value = tc.headerStr() }};\n\
         \x20       hdr_len += 1;\n\
         \x20       if (caller_sys.len > 0) {{\n\
         \x20           hdr_buf[hdr_len] = .{{ .name = \"x-actor\", .value = caller_sys }};\n\
         \x20           hdr_len += 1;\n\
         \x20       }}\n\
         \x20       if (self.internal_token) |itok| {{\n\
         \x20           hdr_buf[hdr_len] = .{{ .name = \"x-internal-token\", .value = itok }};\n\
         \x20           hdr_len += 1;\n\
         \x20       }}\n\
         \x20       const res_status = fetchWithTimeout(arena, &self.http_client, {}, url, payload, hdr_buf[0..hdr_len], &resp_w, {}) catch |err| return switch (err) {{\n\
         \x20           error.HttpTimeout => .{{ .outcome = .{} }},\n\
         \x20           else => .{{ .outcome = .{} }},\n\
         \x20       }};\n\
         \x20       const resp_bytes = resp_w.buffered();\n\
         \x20       var parsed_obj: ?std.json.ObjectMap = null;\n\
         \x20       if (resp_bytes.len > 0) {{\n\
         \x20           if (std.json.parseFromSlice(std.json.Value, arena, resp_bytes, .{{}})) |jp| {{\n\
         \x20               if (jp.value == .object) parsed_obj = jp.value.object;\n\
         \x20           }} else |_| {{}}\n\
         \x20       }}\n\
         \x20       const code = @intFromEnum(res_status);\n\
         \x20       if (code >= 200 and code < 300) {{\n",
        res_unavail_m, zig_method, timeout_ms, timeout_m, res_unavail_m
    ));

    if let Some(ref rt) = act.return_type {
        let zty = zig_value_type(spec, rt, true);
        out.push_str(&format!("            var ret_val: ?{} = null;\n", zty));
        out.push_str(
            "            if (parsed_obj) |obj| {\n                if (obj.get(\"value\")) |vv| {\n",
        );
        match rt {
            ValueType::Int => out.push_str(
                "                    if (vv == .integer) ret_val = vv.integer else if (vv == .string) ret_val = std.fmt.parseInt(i64, vv.string, 10) catch null;\n",
            ),
            ValueType::Bool => {
                out.push_str("                    if (vv == .bool) ret_val = vv.bool;\n")
            }
            ValueType::State { res_idx } => {
                let srp = res_type_ident(spec, &spec.resources[*res_idx].name);
                out.push_str(&format!(
                    "                    if (vv == .string) ret_val = {}State.fromDb(vv.string);\n",
                    srp
                ));
            }
            ValueType::Resource { name, .. } => {
                let rp = res_type_ident(spec, name);
                out.push_str(&format!(
                    "                    if (vv == .object) ret_val = {}.fromJsonObj(arena, vv.object);\n",
                    rp
                ));
            }
            _ => out.push_str(
                "                    if (vv == .string) ret_val = arena.dupe(u8, vv.string) catch null;\n",
            ),
        }
        out.push_str("                }\n            }\n");
        out.push_str(&format!(
            "            return .{{ .outcome = .{}, .value = ret_val }};\n        }}\n",
            ok_m
        ));
    } else {
        out.push_str(&format!(
            "            return .{{ .outcome = .{} }};\n        }}\n",
            ok_m
        ));
    }

    out.push_str(&format!(
        "        if (parsed_obj) |obj| {{\n\
         \x20           if (obj.get(\"outcome\")) |ov| {{\n\
         \x20               if (ov == .string) {{\n\
         \x20                   if ({}Outcome.fromStr(ov.string)) |exact| return .{{ .outcome = exact }};\n\
         \x20               }}\n\
         \x20           }}\n\
         \x20       }}\n\
         \x20       if (code == 401 or code == 403) return .{{ .outcome = .{} }};\n\
         \x20       if (code == 404) return .{{ .outcome = .{} }};\n\
         \x20       if (code == 409) return .{{ .outcome = .{} }};\n\
         \x20       if (code == 408 or code == 504) return .{{ .outcome = .{} }};\n\
         \x20       if (code == 422 or code == 400 or code == 402) return .{{ .outcome = .{} }};\n\
         \x20       return .{{ .outcome = .{} }};\n\
         \x20   }}\n\n",
        ap, unauth_m, nf_m, cc_m, timeout_m, fault_outcome, res_unavail_m
    ));
}

fn emit_outbox_and_event_runtime(spec: &Spec, has_db_rules: bool, out: &mut String) {
    out.push_str(
        "    pub fn runOutboxRelay(self: *Runtime) void {\n\
         \x20       while (!self.draining.load(.acquire)) {\n\
         \x20           if (!self.amqp_client.isConnected()) {\n\
         \x20               self.setupAmqp() catch {\n\
         \x20                   self.io.sleep(Io.Duration.fromMilliseconds(500), .awake) catch break;\n\
         \x20                   continue;\n\
         \x20               };\n\
         \x20           }\n\
         \x20           var arena = std.heap.ArenaAllocator.init(self.gpa);\n\
         \x20           const a = arena.allocator();\n\
         \x20           var published: usize = 0;\n\
         \x20           var had_err = false;\n\
         \x20           if (self.pg_pool.acquire()) |conn| {\n\
         \x20               defer self.pg_pool.release(conn);\n\
         \x20               if (conn.simpleQuery(\"BEGIN\")) |_| {\n\
         \x20                   var tx_aborted = false;\n\
         \x20                   if (conn.query(a, \"SELECT \\\"id\\\", \\\"event_name\\\", \\\"payload_json\\\"::text FROM \\\"outbox_events\\\" WHERE \\\"published_at\\\" IS NULL ORDER BY \\\"id\\\" LIMIT 128 FOR UPDATE SKIP LOCKED\", &.{})) |res| {\n\
         \x20                       if (res.rows.len > 0 and !self.draining.load(.acquire)) {\n\
         \x20                           var msgs_buf: [128]amqp.PublishMsg = undefined;\n\
         \x20                           var id_list: std.ArrayListUnmanaged(u8) = .empty;\n\
         \x20                           var n_msgs: usize = 0;\n\
         \x20                           for (res.rows) |row| {\n\
         \x20                               if (n_msgs >= msgs_buf.len) break;\n\
         \x20                               const oid = row.getIdxStr(0);\n\
         \x20                               const ev_name = row.getIdxStr(1);\n\
         \x20                               const payload_json = row.getIdxStr(2);\n\
         \x20                               var body: []const u8 = payload_json;\n\
         \x20                               var tp: ?[]const u8 = null;\n\
         \x20                               if (std.json.parseFromSlice(std.json.Value, a, payload_json, .{})) |parsed| {\n\
         \x20                                   if (parsed.value == .object) {\n\
         \x20                                       if (parsed.value.object.get(\"payload\")) |pv| if (pv == .string) { body = pv.string; };\n\
         \x20                                       if (parsed.value.object.get(\"traceparent\")) |tv| if (tv == .string) { tp = tv.string; };\n\
         \x20                                   }\n\
         \x20                               } else |_| {}\n\
         \x20                               if (n_msgs > 0) id_list.append(a, ',') catch {};\n\
         \x20                               id_list.appendSlice(a, oid) catch {};\n\
         \x20                               msgs_buf[n_msgs] = .{ .routing_key = ev_name, .body = body, .traceparent = tp };\n\
         \x20                               n_msgs += 1;\n\
         \x20                           }\n\
         \x20                           if (n_msgs > 0) {\n\
         \x20                               if (self.amqp_client.publishBatch(msgs_buf[0..n_msgs])) |_| {\n\
         \x20                                   _ = conn.query(a, \"UPDATE \\\"outbox_events\\\" SET \\\"published_at\\\" = NOW() WHERE \\\"id\\\" = ANY(string_to_array($1, ',')::bigint[])\", &.{id_list.items}) catch {\n\
         \x20                                       _ = conn.simpleQuery(\"ROLLBACK\") catch {};\n\
         \x20                                       tx_aborted = true;\n\
         \x20                                       had_err = true;\n\
         \x20                                   };\n\
         \x20                                   if (!tx_aborted) {\n\
         \x20                                       _ = self.metrics.outbox_published.fetchAdd(@intCast(n_msgs), .monotonic);\n\
         \x20                                       published = n_msgs;\n\
         \x20                                   }\n\
         \x20                               } else |_| {\n\
         \x20                                   _ = conn.simpleQuery(\"ROLLBACK\") catch {};\n\
         \x20                                   tx_aborted = true;\n\
         \x20                                   had_err = true;\n\
         \x20                               }\n\
         \x20                           }\n\
         \x20                       }\n\
         \x20                   } else |_| {\n\
         \x20                       _ = conn.simpleQuery(\"ROLLBACK\") catch {};\n\
         \x20                       tx_aborted = true;\n\
         \x20                       had_err = true;\n\
         \x20                   }\n\
         \x20                   if (!tx_aborted) {\n\
         \x20                       conn.commit() catch {\n\
         \x20                           _ = conn.simpleQuery(\"ROLLBACK\") catch {};\n\
         \x20                           had_err = true;\n\
         \x20                       };\n\
         \x20                   }\n\
         \x20               } else |_| {\n\
         \x20                   had_err = true;\n\
         \x20               }\n\
         \x20           } else |_| {\n\
         \x20               had_err = true;\n\
         \x20           }\n\
         \x20           arena.deinit();\n\
         \x20           if (had_err) {\n\
         \x20               self.io.sleep(Io.Duration.fromMilliseconds(200), .awake) catch break;\n\
         \x20           } else if (published == 0) {\n\
         \x20               self.io.sleep(Io.Duration.fromMilliseconds(20), .awake) catch break;\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\n",
    );

    for ev in &spec.events {
        emit_zig_event_handler(spec, has_db_rules, ev, out);
    }

    out.push_str(
        "    pub const AckMsg = struct { conn_gen: u64, delivery_tag: u64, ok: bool };\n\
         \x20   pub const ConsumerSession = struct {\n\
         \x20       ack_buf: [256]AckMsg = undefined,\n\
         \x20       ack_q: Io.Queue(AckMsg) = undefined,\n\
         \x20       conn_gen: std.atomic.Value(u64) = .init(0),\n\
         \x20   };\n\
         \x20   pub const EventJob = struct {\n\
         \x20       queue_name: []const u8,\n\
         \x20       session_idx: usize,\n\
         \x20       conn_gen: u64,\n\
         \x20       delivery_tag: u64,\n\
         \x20       body: []u8,\n\
         \x20       traceparent: ?[]u8,\n\
         \x20   };\n\
         \x20   pub const EventRuntimeState = struct {\n\
         \x20       job_buf: [256]EventJob = undefined,\n\
         \x20       job_q: Io.Queue(EventJob) = undefined,\n\
         \x20   };\n\n\
         \x20   fn flushSessionAcks(io: Io, sess: *ConsumerSession, conn: *amqp.AmqpConn, gen: u64) void {\n\
         \x20       var drain_buf: [32]AckMsg = undefined;\n\
         \x20       while (true) {\n\
         \x20           const n = sess.ack_q.getUncancelable(io, &drain_buf, 0) catch break;\n\
         \x20           if (n == 0) break;\n\
         \x20           for (drain_buf[0..n]) |a| {\n\
         \x20               if (a.conn_gen != gen) continue;\n\
         \x20               if (a.ok) conn.basicAck(a.delivery_tag) catch {} else conn.basicNack(a.delivery_tag) catch {};\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\n\
         \x20   /// Shared M:N work-stealing event worker using cancelable `job_q.getOne` and non-blocking\n\
         \x20   /// generation-checked `ack_q` puts so reconnects or queue closure can never deadlock workers.\n\
         \x20   pub fn runEventWorker(self: *Runtime) void {\n\
         \x20       const job_q = &self.event_state.job_q;\n\
         \x20       while (true) {\n\
         \x20           const job = job_q.getOne(self.io) catch break;\n\
         \x20           defer self.gpa.free(job.body);\n\
         \x20           defer if (job.traceparent) |tp| self.gpa.free(tp);\n\
         \x20           var arena = std.heap.ArenaAllocator.init(self.gpa);\n\
         \x20           defer arena.deinit();\n\
         \x20           _ = self.metrics.events_inflight.fetchAdd(1, .release);\n\
         \x20           const ok = self.dispatchEvent(arena.allocator(), job.queue_name, job.body, job.traceparent);\n\
         \x20           if (ok) _ = self.metrics.events_ok.fetchAdd(1, .monotonic) else _ = self.metrics.events_err.fetchAdd(1, .monotonic);\n\
         \x20           if (job.session_idx < self.consumer_sessions.len) {\n\
         \x20               const sess = &self.consumer_sessions[job.session_idx];\n\
         \x20               if (sess.conn_gen.load(.acquire) == job.conn_gen) {\n\
         \x20                   const msg = AckMsg{ .conn_gen = job.conn_gen, .delivery_tag = job.delivery_tag, .ok = ok };\n\
         \x20                   _ = sess.ack_q.putUncancelable(self.io, &.{msg}, 0) catch {};\n\
         \x20               }\n\
         \x20           }\n\
         \x20           _ = self.metrics.events_inflight.fetchSub(1, .release);\n\
         \x20       }\n\
         \x20   }\n\n\
         \x20   pub fn runEventConsumer(self: *Runtime, session_idx: usize, queue_name: []const u8) void {\n\
         \x20       const sess = &self.consumer_sessions[session_idx];\n\
         \x20       const job_q = &self.event_state.job_q;\n\
         \x20       while (!self.draining.load(.acquire)) {\n\
         \x20           if (!self.amqp_client.topology_ready.load(.acquire)) {\n\
         \x20               self.setupAmqp() catch {\n\
         \x20                   self.io.sleep(Io.Duration.fromMilliseconds(500), .awake) catch break;\n\
         \x20                   continue;\n\
         \x20               };\n\
         \x20           }\n\
         \x20           const conn = amqp.AmqpConn.connect(self.gpa, self.amqp_client.url) catch {\n\
         \x20               self.io.sleep(Io.Duration.fromMilliseconds(500), .awake) catch break;\n\
         \x20               continue;\n\
         \x20           };\n\
         \x20           defer conn.close();\n\
         \x20           const gen = sess.conn_gen.fetchAdd(1, .acq_rel) + 1;\n\
         \x20           // Discard any stale acks from prior connection generations before consuming.\n\
         \x20           var stale_buf: [32]AckMsg = undefined;\n\
         \x20           while ((sess.ack_q.getUncancelable(self.io, &stale_buf, 0) catch 0) > 0) {}\n\
         \x20           conn.basicQos(128) catch {\n\
         \x20               self.amqp_client.topology_ready.store(false, .release);\n\
         \x20               self.setupAmqp() catch {};\n\
         \x20               self.io.sleep(Io.Duration.fromMilliseconds(500), .awake) catch break;\n\
         \x20               continue;\n\
         \x20           };\n\
         \x20           conn.basicConsume(queue_name, queue_name) catch {\n\
         \x20               self.amqp_client.topology_ready.store(false, .release);\n\
         \x20               self.setupAmqp() catch {};\n\
         \x20               self.io.sleep(Io.Duration.fromMilliseconds(500), .awake) catch break;\n\
         \x20               continue;\n\
         \x20           };\n\
         \x20           var consume_err = false;\n\
         \x20           while (!self.draining.load(.acquire)) {\n\
         \x20               flushSessionAcks(self.io, sess, conn, gen);\n\
         \x20               const maybe_del = conn.nextDeliveryTimeout(self.gpa, 10) catch {\n\
         \x20                   self.amqp_client.topology_ready.store(false, .release);\n\
         \x20                   consume_err = true;\n\
         \x20                   break;\n\
         \x20               };\n\
         \x20               if (maybe_del) |del| {\n\
         \x20                   self.gpa.free(del.routing_key);\n\
         \x20                   job_q.putOne(self.io, .{\n\
         \x20                       .queue_name = queue_name,\n\
         \x20                       .session_idx = session_idx,\n\
         \x20                       .conn_gen = gen,\n\
         \x20                       .delivery_tag = del.delivery_tag,\n\
         \x20                       .body = @constCast(del.body),\n\
         \x20                       .traceparent = if (del.traceparent) |tp| @constCast(tp) else null,\n\
         \x20                   }) catch {\n\
         \x20                       conn.basicNack(del.delivery_tag) catch {};\n\
         \x20                       self.gpa.free(del.body);\n\
         \x20                       if (del.traceparent) |tp| self.gpa.free(tp);\n\
         \x20                       consume_err = true;\n\
         \x20                       break;\n\
         \x20                   };\n\
         \x20               }\n\
         \x20           }\n\
         \x20           if (consume_err and !self.draining.load(.acquire)) {\n\
         \x20               self.io.sleep(Io.Duration.fromMilliseconds(200), .awake) catch break;\n\
         \x20           }\n\
         \x20           // On graceful drain, wait for in-flight workers and flush their pending ACKs before closing channel.\n\
         \x20           if (self.draining.load(.acquire)) {\n\
         \x20               var wait_iters: usize = 0;\n\
         \x20               while (self.metrics.events_inflight.load(.acquire) > 0 and wait_iters < 500) : (wait_iters += 1) {\n\
         \x20                   flushSessionAcks(self.io, sess, conn, gen);\n\
         \x20                   self.io.sleep(Io.Duration.fromMilliseconds(10), .awake) catch break;\n\
         \x20               }\n\
         \x20               flushSessionAcks(self.io, sess, conn, gen);\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\n\
         \x20   fn dispatchEvent(self: *Runtime, arena: Allocator, ev_name: []const u8, body: []const u8, incoming_tp: ?[]const u8) bool {\n",
    );
    for ev in &spec.events {
        out.push_str(&format!(
            "        if (std.mem.eql(u8, ev_name, {})) return self.handleEvent_{}(arena, body, incoming_tp);\n",
            zig_str_lit(&ev.name),
            ev_fn_slug(spec, &ev.name)
        ));
    }
    out.push_str("        return true;\n    }\n\n");
}

fn emit_embedded_tests(spec: &Spec, out: &mut String) {
    out.push_str(
        "test \"compiled invariants, PII redaction, HTTP safety, internal auth, and runtime modules\" {\n\
         \x20   std.testing.refAllDecls(@This());\n\
         \x20   _ = pg;\n\
         \x20   _ = amqp;\n\
         \x20   _ = oidc;\n",
    );

    for (ri, r) in spec.resources.iter().enumerate() {
        let rp = res_type_ident(spec, &r.name);
        let vname = format!("item_{}", ri);
        out.push_str(&format!("    const {} = {}{{}};\n", vname, rp));
        out.push_str(&format!("    _ = {}.validate();\n", vname));
        if r.fields.iter().any(|f| f.is_pii) {
            out.push_str(&format!(
                "    const dbg_{} = try std.fmt.allocPrint(std.testing.allocator, \"{{f}}\", .{{{}}});\n\
                 \x20   defer std.testing.allocator.free(dbg_{});\n\
                 \x20   try std.testing.expect(std.mem.indexOf(u8, dbg_{}, \"[REDACTED]\") != null);\n\
                 \x20   // Verify internal JSON round-trip preserves all fields including PII!\n\
                 \x20   var pii_jw_{}: Io.Writer.Allocating = .init(std.testing.allocator);\n\
                 \x20   defer pii_jw_{}.deinit();\n\
                 \x20   try {}.writeJson(&pii_jw_{}.writer);\n\
                 \x20   try std.testing.expect(std.mem.indexOf(u8, pii_jw_{}.written(), \"[REDACTED]\") == null);\n",
                ri, vname, ri, ri, ri, ri, vname, ri, ri
            ));
        }
        for (si, p_opt) in r.state_parent_map.iter().enumerate() {
            if let Some(pi) = p_opt {
                if let (Some(cs), Some(ps)) = (r.states.get(si), r.states.get(*pi)) {
                    out.push_str(&format!(
                        "    try std.testing.expect({}State.{}.matches(.{}));\n",
                        rp,
                        state_enum_member(r, cs),
                        state_enum_member(r, ps)
                    ));
                }
            }
        }
    }

    for (ci, cg) in spec.groups.iter().enumerate() {
        for (ai, ag) in spec.groups.iter().enumerate() {
            if spec
                .group_closure
                .get(ci)
                .and_then(|r| r.get(ai))
                .copied()
                .unwrap_or(false)
            {
                out.push_str(&format!(
                    "    try std.testing.expect(Group.{}.implies(.{}));\n",
                    group_enum_member(spec, &cg.name),
                    group_enum_member(spec, &ag.name)
                ));
            }
        }
    }

    if let Some(first_grp) = spec.groups.first() {
        out.push_str(&format!(
            "    {{\n        var dummy_rt: Runtime = undefined;\n        try std.testing.expect(!dummy_rt.checkGroup({}, {}, false, .{}, &.{{}}));\n    }}\n",
            zig_str_lit(&first_grp.name),
            zig_str_lit(&first_grp.name),
            group_enum_member(spec, &first_grp.name)
        ));
    }
    for s in &spec.systems {
        for &gi in &s.group_idxs {
            if let Some(g) = spec.groups.get(gi) {
                let sc = sys_screaming_ident(spec, &s.name);
                let gm = group_enum_member(spec, &g.name);
                out.push_str(&format!(
                    "    {{\n\
                     \x20       var sys_rt: Runtime = undefined;\n\
                     \x20       try std.testing.expect(sys_rt.checkGroup(SYSTEM_{}, SYSTEM_{}, true, .{}, &.{{}}));\n\
                     \x20       // A human JWT caller whose `sub` matches a system name must NOT inherit system groups!\n\
                     \x20       try std.testing.expect(!sys_rt.checkGroup(SYSTEM_{}, SYSTEM_{}, false, .{}, &.{{}}));\n\
                     \x20   }}\n",
                    sc, sc, gm, sc, sc, gm
                ));
            }
        }
    }

    // Checked arithmetic, constant-time token compare, CSPRNG IDs, and `std.http.Server` -> `handleHttp` tests
    out.push_str(
        "    {\n\
         \x20       var ov = false;\n\
         \x20       _ = checkedToI64(checkedAdd(@as(i128, std.math.maxInt(i64)), 1, &ov), &ov);\n\
         \x20       try std.testing.expect(ov);\n\
         \x20       try std.testing.expect(constantTimeTokenEql(\"svc-secret-token\", \"svc-secret-token\"));\n\
         \x20       try std.testing.expect(!constantTimeTokenEql(\"svc-secret-token\", \"svc-secret-wrong\"));\n\
         \x20       try std.testing.expect(!constantTimeTokenEql(\"\", \"\"));\n\
         \x20       try std.testing.expect(!isValidTraceparent(\"00-ZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZ-0123456789abcdef-01\"));\n\
         \x20       try std.testing.expect(isValidTraceparent(\"00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01\"));\n\
         \x20       var ar = std.heap.ArenaAllocator.init(std.testing.allocator);\n\
         \x20       defer ar.deinit();\n\
         \x20       const a = ar.allocator();\n\
         \x20       var jw: Io.Writer.Allocating = .init(a);\n\
         \x20       try writeJsonStr(&jw.writer, \"a\\\"b\\\\c\\n\\x01\");\n\
         \x20       try std.testing.expectEqualStrings(\"\\\"a\\\\\\\"b\\\\\\\\c\\\\n\\\\u0001\\\"\", jw.written());\n\
         \x20       var uw: Io.Writer.Allocating = .init(a);\n\
         \x20       try writeUrlPathSeg(&uw.writer, \"id/with space?x=1\");\n\
         \x20       try std.testing.expectEqualStrings(\"id%2Fwith%20space%3Fx%3D1\", uw.written());\n\
         \x20       try std.testing.expectEqualStrings(\"id/with space?x=1\", percentDecode(a, uw.written(), false));\n\n\
         \x20       // Real `std.http.Server` -> `handleHttp` verification in ReleaseSafe:\n\
         \x20       // 1) Bodiless `POST /healthz` with no Content-Length returns 411 + keep_alive=false (zero panic!).\n\
         \x20       // 2) `POST /healthz` with Content-Length returns 200 + keep_alive=false without draining unread body.\n\
         \x20       // 3) Oversized `Content-Length` (> 1 MiB) returns 413 + keep_alive=false immediately.\n\
         \x20       // 4) `GET /healthz` returns 200 + keep_alive=true.\n\
         \x20       // 5) `BSPEC_INTERNAL_TOKEN` rejects spoofed internal `x-actor` without valid `x-internal-token`.\n\
         \x20       var threaded: Io.Threaded = .init(std.testing.allocator, .{});\n\
         \x20       defer threaded.deinit();\n\
         \x20       var rt = Runtime.init(std.testing.allocator, threaded.io(), \"postgres://postgres:postgres@127.0.0.1:5432/test\", \"amqp://guest:guest@127.0.0.1:5672/%2f\", \"test.events\", .{}, .{ .enabled = true, .dev_allow_x_actor = false }, null, \"internal-secret-99\");\n\
         \x20       defer rt.deinit();\n\n\
         \x20       const id1 = try rt.genResourceId(a, \"order\");\n\
         \x20       const id2 = try rt.genResourceId(a, \"order\");\n\
         \x20       try std.testing.expectEqual(@as(usize, 6 + 32), id1.len);\n\
         \x20       try std.testing.expect(!std.mem.eql(u8, id1, id2));\n\n\
         \x20       {\n\
         \x20           const raw = try a.dupe(u8, \"POST /healthz HTTP/1.1\\r\\nHost: localhost\\r\\n\\r\\n\");\n\
         \x20           var ir = Io.Reader.fixed(raw);\n\
         \x20           var ow: Io.Writer.Allocating = .init(a);\n\
         \x20           var srv = std.http.Server.init(&ir, &ow.writer);\n\
         \x20           var req = try srv.receiveHead();\n\
         \x20           try std.testing.expect(!rt.handleHttp(&req));\n\
         \x20           try std.testing.expect(std.mem.startsWith(u8, ow.written(), \"HTTP/1.1 411\"));\n\
         \x20       }\n\
         \x20       {\n\
         \x20           const raw = try a.dupe(u8, \"POST /healthz HTTP/1.1\\r\\nHost: localhost\\r\\nContent-Length: 16\\r\\n\\r\\n\");\n\
         \x20           var ir = Io.Reader.fixed(raw);\n\
         \x20           var ow: Io.Writer.Allocating = .init(a);\n\
         \x20           var srv = std.http.Server.init(&ir, &ow.writer);\n\
         \x20           var req = try srv.receiveHead();\n\
         \x20           try std.testing.expect(!rt.handleHttp(&req));\n\
         \x20           try std.testing.expect(std.mem.startsWith(u8, ow.written(), \"HTTP/1.1 200\"));\n\
         \x20       }\n\
         \x20       {\n\
         \x20           const raw = try a.dupe(u8, \"POST /actions/Any HTTP/1.1\\r\\nHost: localhost\\r\\nContent-Length: 2097152\\r\\n\\r\\n\");\n\
         \x20           var ir = Io.Reader.fixed(raw);\n\
         \x20           var ow: Io.Writer.Allocating = .init(a);\n\
         \x20           var srv = std.http.Server.init(&ir, &ow.writer);\n\
         \x20           var req = try srv.receiveHead();\n\
         \x20           try std.testing.expect(!rt.handleHttp(&req));\n\
         \x20           try std.testing.expect(std.mem.startsWith(u8, ow.written(), \"HTTP/1.1 413\"));\n\
         \x20       }\n\
         \x20       {\n\
         \x20           const raw = try a.dupe(u8, \"GET /healthz HTTP/1.1\\r\\nHost: localhost\\r\\n\\r\\n\");\n\
         \x20           var ir = Io.Reader.fixed(raw);\n\
         \x20           var ow: Io.Writer.Allocating = .init(a);\n\
         \x20           var srv = std.http.Server.init(&ir, &ow.writer);\n\
         \x20           var req = try srv.receiveHead();\n\
         \x20           try std.testing.expect(rt.handleHttp(&req));\n\
         \x20           try std.testing.expect(std.mem.startsWith(u8, ow.written(), \"HTTP/1.1 200\"));\n\
         \x20       }\n\
         \x20       {\n\
         \x20           const raw = try a.dupe(u8, \"POST /nonexistent HTTP/1.1\\r\\nHost: localhost\\r\\nContent-Length: 2\\r\\nx-actor: SpoofSys\\r\\nx-internal-token: wrong\\r\\n\\r\\n{}\");\n\
         \x20           var ir = Io.Reader.fixed(raw);\n\
         \x20           var ow: Io.Writer.Allocating = .init(a);\n\
         \x20           var srv = std.http.Server.init(&ir, &ow.writer);\n\
         \x20           var req = try srv.receiveHead();\n\
         \x20           try std.testing.expect(!rt.handleHttp(&req));\n\
         \x20           try std.testing.expect(std.mem.startsWith(u8, ow.written(), \"HTTP/1.1 401\"));\n\
         \x20       }\n\
         \x20   }\n",
    );

    out.push_str("}\n");
}
