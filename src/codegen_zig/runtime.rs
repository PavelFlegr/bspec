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
        for (i, g) in spec.groups.iter().enumerate() {
            out.push_str(&format!("    {} = {},\n", zig_enum_member(&g.name), i));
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
                    ancs.push(format!("ancestor == .{}", zig_enum_member(&ag.name)));
                }
            }
            if !ancs.is_empty() {
                any_anc = true;
                arms.push_str(&format!(
                    "            .{} => {},\n",
                    zig_enum_member(&cg.name),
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
            zig_enum_member(&g.name)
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
            to_screaming(&s.name),
            zig_str_lit(&s.name)
        ));
    }
    out.push_str("\npub fn isDeclaredSystem(actor: []const u8) bool {\n");
    for s in &spec.systems {
        out.push_str(&format!(
            "    if (std.mem.eql(u8, actor, SYSTEM_{})) return true;\n",
            to_screaming(&s.name)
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
            .map(|g| format!(".{}", zig_enum_member(&g.name)))
            .collect();
        if grp_lits.is_empty() {
            out.push_str(&format!(
                "    if (std.mem.eql(u8, actor, SYSTEM_{})) return &.{{}};\n",
                to_screaming(&s.name)
            ));
        } else {
            out.push_str(&format!(
                "    if (std.mem.eql(u8, actor, SYSTEM_{})) return &.{{ {} }};\n",
                to_screaming(&s.name),
                grp_lits.join(", ")
            ));
        }
    }
    if spec.systems.is_empty() {
        out.push_str("    _ = actor;\n");
    }
    out.push_str("    return &.{};\n}\n\n");

    out.push_str("pub const SystemUrls = struct {\n    default_base: []const u8 = \"http://127.0.0.1:8081\",\n");
    for s in &spec.systems {
        out.push_str(&format!(
            "    {}: []const u8 = \"http://127.0.0.1:8081\",\n",
            zig_sys_field(&s.name)
        ));
    }
    out.push_str("\n    pub fn fromEnv(env: *const std.process.Environ.Map) SystemUrls {\n");
    out.push_str("        const def = env.get(\"DOWNSTREAM_BASE_URL\") orelse \"http://127.0.0.1:8081\";\n        return .{\n            .default_base = def,\n");
    for s in &spec.systems {
        out.push_str(&format!(
            "            .{} = env.get(\"{}_URL\") orelse def,\n",
            zig_sys_field(&s.name),
            to_screaming(&s.name)
        ));
    }
    out.push_str("        };\n    }\n};\n\n");

    // 3. Checked `i128` arithmetic, JSON escaping, URL encoding & trace helpers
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

    // 8. Embedded unit tests (invariants, PII redaction, group closure, state_parent_map, checked math, + runtime modules!)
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
         const TxFail = error{ Conflict, Rule, InvalidState, NotFound, Db, OutOfMemory };\n\n\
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
    let ufields = resource_user_fields(r);

    if !r.states.is_empty() {
        out.push_str(&format!("pub const {}State = enum(u16) {{\n", rp));
        for (si, st) in r.states.iter().enumerate() {
            out.push_str(&format!("    {} = {},\n", zig_enum_member(st), si));
        }
        let def = r
            .initial_state
            .as_deref()
            .unwrap_or_else(|| r.states[0].as_str());
        out.push_str("\n    pub fn asStr(self: @This()) []const u8 {\n        return switch (self) {\n");
        for st in &r.states {
            out.push_str(&format!(
                "            .{} => {},\n",
                zig_enum_member(st),
                zig_str_lit(st)
            ));
        }
        out.push_str("        };\n    }\n\n    pub fn fromDb(s: []const u8) @This() {\n");
        for st in &r.states {
            out.push_str(&format!(
                "        if (std.mem.eql(u8, s, {})) return .{};\n",
                zig_str_lit(st),
                zig_enum_member(st)
            ));
        }
        out.push_str(&format!(
            "        return .{};\n    }}\n\n",
            zig_enum_member(def)
        ));

        // `parent(self)` and `matches(self, target)` honoring `ResourceDecl.state_parent_map`
        out.push_str("    pub fn parent(self: @This()) ?@This() {\n");
        let any_parent = r.state_parent_map.iter().any(|p| p.is_some());
        if any_parent {
            out.push_str("        return switch (self) {\n");
            for (si, p_opt) in r.state_parent_map.iter().enumerate() {
                if let Some(pi) = p_opt {
                    if let (Some(child_s), Some(parent_s)) = (r.states.get(si), r.states.get(*pi)) {
                        out.push_str(&format!(
                            "            .{} => .{},\n",
                            zig_enum_member(child_s),
                            zig_enum_member(parent_s)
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
            zig_enum_member(def)
        ));
    }
    for f in &ufields {
        let def = zig_zero_expr(spec, &f.ty, false);
        out.push_str(&format!(
            "    {}: {} = {},\n",
            zig_struct_field(&f.name),
            zig_field_type(spec, r, &f.ty),
            def
        ));
    }
    out.push_str("    version: i64 = 1,\n\n");

    // PII-redacted formatter
    out.push_str("    pub fn format(self: @This(), w: *Io.Writer) Io.Writer.Error!void {\n");
    out.push_str(&format!(
        "        try w.print(\"{}{{{{ id={{s}}\", .{{self.id}});\n",
        rp
    ));
    if !r.states.is_empty() {
        out.push_str("        try w.print(\", state={s}\", .{self.state.asStr()});\n");
    }
    for f in &ufields {
        if f.is_pii {
            out.push_str(&format!(
                "        try w.writeAll(\", {}=[REDACTED]\");\n",
                f.name.replace('"', "\\\"")
            ));
        } else {
            let zf = zig_struct_field(&f.name);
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
    out.push_str("    pub fn fromRow(row: pg.Row) @This() {\n        return .{\n            .id = row.getStr(\"id\"),\n");
    if !r.states.is_empty() {
        out.push_str(&format!(
            "            .state = {}State.fromDb(row.getStr(\"state\")),\n",
            rp
        ));
    }
    for f in &ufields {
        let zf = zig_struct_field(&f.name);
        let col = sql_raw_ident(&f.name);
        match &f.ty {
            ValueType::Int => out.push_str(&format!(
                "            .{} = row.getInt({}),\n",
                zf,
                zig_str_lit(&col)
            )),
            ValueType::Bool => out.push_str(&format!(
                "            .{} = row.getBool({}),\n",
                zf,
                zig_str_lit(&col)
            )),
            ValueType::State { res_idx } => {
                let srp = res_type_ident(spec, &spec.resources[*res_idx].name);
                out.push_str(&format!(
                    "            .{} = {}State.fromDb(row.getStr({})),\n",
                    zf,
                    srp,
                    zig_str_lit(&col)
                ));
            }
            _ => out.push_str(&format!(
                "            .{} = row.getStr({}),\n",
                zf,
                zig_str_lit(&col)
            )),
        }
    }
    out.push_str("            .version = row.getInt(\"version\"),\n        };\n    }\n\n");

    // `writeJson(self, w)` (PII-safe JSON serializer for HTTP return values)
    out.push_str(
        "    pub fn writeJson(self: @This(), w: *Io.Writer) Io.Writer.Error!void {\n\
         \x20       try w.writeAll(\"{\\\"id\\\":\");\n\
         \x20       try writeJsonStr(w, self.id);\n",
    );
    if !r.states.is_empty() {
        out.push_str(
            "        try w.writeAll(\",\\\"state\\\":\");\n\
             \x20       try writeJsonStr(w, self.state.asStr());\n",
        );
    }
    for f in &ufields {
        if f.is_pii {
            continue;
        }
        let zf = zig_struct_field(&f.name);
        let key_prefix = format!(",{}", json_quote(&f.name));
        out.push_str(&format!(
            "        try w.writeAll({}:);\n",
            zig_str_lit(&format!("{}:", key_prefix))
        ).replace(":);", ");"));
        match &f.ty {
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
    out.push_str(
        "        try w.print(\",\\\"version\\\":{d}}}\", .{self.version});\n\
         \x20   }\n\n",
    );

    // `fromJsonObj(arena, obj)` & `cloneToArena(arena, src)`
    out.push_str(
        "    pub fn fromJsonObj(arena: Allocator, obj: std.json.ObjectMap) @This() {\n\
         \x20       var out: @This() = .{};\n\
         \x20       if (obj.get(\"id\")) |v| if (v == .string) { out.id = arena.dupe(u8, v.string) catch \"\"; };\n",
    );
    if !r.states.is_empty() {
        out.push_str(&format!(
            "        if (obj.get(\"state\")) |v| if (v == .string) {{ out.state = {}State.fromDb(v.string); }};\n",
            rp
        ));
    }
    for f in &ufields {
        let zf = zig_struct_field(&f.name);
        let jname = zig_str_lit(&f.name);
        match &f.ty {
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
    out.push_str(
        "        if (obj.get(\"version\")) |v| if (v == .integer) { out.version = v.integer; };\n\
         \x20       return out;\n\
         \x20   }\n\n",
    );

    out.push_str(
        "    pub fn cloneToArena(arena: Allocator, src: @This()) @This() {\n\
         \x20       var out = src;\n\
         \x20       out.id = arena.dupe(u8, src.id) catch \"\";\n",
    );
    for f in &ufields {
        if matches!(
            f.ty,
            ValueType::Key | ValueType::Actor | ValueType::Resource { .. } | ValueType::Unknown
        ) {
            let zf = zig_struct_field(&f.name);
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
    out.push_str(&format!("pub const {}Outcome = enum(u16) {{\n", ap));

    let builtins = [
        ErrorCategory::Ok,
        ErrorCategory::Unauthorized,
        ErrorCategory::InvalidState,
        ErrorCategory::RuleViolation,
        ErrorCategory::ResourceUnavailable,
        ErrorCategory::Timeout,
        ErrorCategory::NotFound,
        ErrorCategory::ConcurrencyConflict,
        ErrorCategory::DuplicateRequest,
    ];
    let mut seen = HashSet::new();
    let mut cats: Vec<ErrorCategory> = Vec::new();
    let mut idx_usize = 0usize;

    for b in builtins {
        let cname = b.as_str().to_string();
        if seen.insert(cname.clone()) {
            out.push_str(&format!(
                "    {} = {},\n",
                zig_enum_member(&cname),
                idx_usize
            ));
            cats.push(b);
            idx_usize += 1;
        }
    }
    for br in &act.branches {
        let cname = br.category.as_str().to_string();
        if seen.insert(cname.clone()) {
            out.push_str(&format!(
                "    {} = {},\n",
                zig_enum_member(&cname),
                idx_usize
            ));
            cats.push(br.category.clone());
            idx_usize += 1;
        }
    }
    for df in &act.declared_faults {
        if seen.insert(df.clone()) {
            out.push_str(&format!("    {} = {},\n", zig_enum_member(df), idx_usize));
            cats.push(ErrorCategory::Fault(df.clone()));
            idx_usize += 1;
        }
    }

    out.push_str(
        "\n    pub fn httpStatus(self: @This()) std.http.Status {\n        return switch (self) {\n",
    );
    for c in &cats {
        let cp = zig_enum_member(c.as_str());
        let st = match c {
            ErrorCategory::Ok => ".ok",
            ErrorCategory::Unauthorized => ".forbidden",
            ErrorCategory::NotFound => ".not_found",
            ErrorCategory::ConcurrencyConflict | ErrorCategory::DuplicateRequest => ".conflict",
            ErrorCategory::InvalidState | ErrorCategory::RuleViolation | ErrorCategory::Fault(_) => {
                ".unprocessable_entity"
            }
            ErrorCategory::Timeout => ".gateway_timeout",
            ErrorCategory::ResourceUnavailable => ".service_unavailable",
        };
        out.push_str(&format!("            .{} => {},\n", cp, st));
    }
    out.push_str("        };\n    }\n\n    pub fn fromStr(s: []const u8) ?@This() {\n");
    for c in &cats {
        out.push_str(&format!(
            "        if (std.mem.eql(u8, s, {})) return .{};\n",
            zig_str_lit(c.as_str()),
            zig_enum_member(c.as_str())
        ));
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
        let asn = fn_slug(&act.name);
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
        let asn = fn_slug(&act.name);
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
    out.push_str(
        "pub const Runtime = struct {\n\
         \x20   gpa: Allocator,\n\
         \x20   io: Io,\n\
         \x20   pg_pool: pg.PgPool,\n\
         \x20   amqp_client: amqp.AmqpClient,\n\
         \x20   http_client: std.http.Client,\n\
         \x20   urls: SystemUrls,\n\
         \x20   oidc_verifier: oidc.OidcVerifier,\n\
         \x20   metrics: Metrics = .{},\n\
         \x20   draining: std.atomic.Value(bool) = .init(false),\n\
         \x20   otlp_endpoint: ?[]const u8 = null,\n\
         \x20   bg_group: Io.Group = .init,\n",
    );
    if has_events {
        out.push_str("    consumer_sessions: []ConsumerSession = &.{},\n");
    }
    out.push_str(
        "\n    pub fn init(gpa: Allocator, io: Io, db_url: []const u8, amqp_url: []const u8, amqp_exchange: []const u8, urls: SystemUrls, oidc_cfg: oidc.OidcConfig, otlp_ep: ?[]const u8) Runtime {\n",
    );
    if has_events {
        out.push_str(
            "        const sessions = gpa.alloc(ConsumerSession, SPEC_EVENT_QUEUES.len) catch @panic(\"OOM\");\n\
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
         \x20           .amqp_client = amqp.AmqpClient.init(gpa, io, amqp_url, amqp_exchange),\n\
         \x20           .http_client = .{ .allocator = gpa, .io = io },\n\
         \x20           .urls = urls,\n\
         \x20           .oidc_verifier = oidc.OidcVerifier.init(gpa, io, oidc_cfg),\n\
         \x20           .otlp_endpoint = otlp_ep,\n",
    );
    if has_events {
        out.push_str("            .consumer_sessions = sessions,\n");
    }
    out.push_str(
        "        };\n\
         \x20   }\n\n\
         \x20   pub fn deinit(self: *Runtime) void {\n\
         \x20       self.draining.store(true, .monotonic);\n\
         \x20       self.bg_group.cancel(self.io);\n",
    );
    if has_events {
        out.push_str("        if (self.consumer_sessions.len > 0) self.gpa.free(self.consumer_sessions);\n");
    }
    out.push_str(
        "        self.oidc_verifier.deinit();\n\
         \x20       self.amqp_client.deinit();\n\
         \x20       self.pg_pool.deinit();\n\
         \x20       self.http_client.deinit();\n\
         \x20   }\n\n\
         \x20   pub fn isReady(self: *Runtime) bool {\n\
         \x20       if (self.draining.load(.monotonic)) return false;\n\
         \x20       if (!self.amqp_client.isConnected()) return false;\n\
         \x20       return self.pg_pool.ping();\n\
         \x20   }\n\n\
         \x20   pub fn setupAmqp(self: *Runtime) !void {\n\
         \x20       try self.amqp_client.connectAndSetup(SPEC_EVENT_QUEUES);\n\
         \x20   }\n\n\
         \x20   /// Non-blocking OTLP HTTP/JSON span export via `bg_group.concurrent` (no leaked futures).\n\
         \x20   pub fn emitOtelSpan(self: *Runtime, tc: TraceCtx, name: []const u8, start_ns: u64, end_ns: u64, status_code: u16) void {\n\
         \x20       const ep = self.otlp_endpoint orelse return;\n\
         \x20       if (self.draining.load(.monotonic)) return;\n\
         \x20       const span_copy = self.gpa.dupe(u8, name) catch return;\n\
         \x20       self.bg_group.concurrent(self.io, struct {\n\
         \x20           fn send(rt: *Runtime, endpoint: []const u8, t: TraceCtx, span_name: []u8, s_ns: u64, e_ns: u64, code: u16) void {\n\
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
         \x20               _ = rt.http_client.fetch(.{\n\
         \x20                   .location = .{ .url = url },\n\
         \x20                   .method = .POST,\n\
         \x20                   .payload = bw.written(),\n\
         \x20                   .headers = .{ .content_type = .{ .override = \"application/json\" } },\n\
         \x20               }) catch {};\n\
         \x20           }\n\
         \x20       }.send, .{ self, ep, tc, span_copy, start_ns, end_ns, status_code }) catch {\n\
         \x20           self.gpa.free(span_copy);\n\
         \x20       };\n\
         \x20   }\n\n\
         \x20   /// Checks group membership safely: declared systems use ONLY their declared `systemGroups`,\n\
         \x20   /// while human/JWT callers check `caller_jwt_groups` ONLY (never `Group.fromName(actor)`!).\n\
         \x20   pub fn checkGroup(_: *Runtime, target_actor: []const u8, caller_actor: []const u8, want: Group, caller_jwt_groups: []const Group) bool {\n\
         \x20       if (isDeclaredSystem(target_actor)) {\n\
         \x20           for (systemGroups(target_actor)) |g| {\n\
         \x20               if (g.implies(want)) return true;\n\
         \x20           }\n\
         \x20           return false;\n\
         \x20       }\n\
         \x20       if (caller_actor.len > 0 and std.mem.eql(u8, target_actor, caller_actor)) {\n\
         \x20           for (caller_jwt_groups) |g| {\n\
         \x20               if (g.implies(want)) return true;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       return false;\n\
         \x20   }\n\n\
         \x20   pub fn evalSqlBool(self: *Runtime, arena: Allocator, tx_conn: ?*pg.PgConn, sql: [:0]const u8, params: []const ?[]const u8) bool {\n\
         \x20       if (tx_conn) |c| {\n\
         \x20           const res = c.query(arena, sql, params) catch return false;\n\
         \x20           return res.rows.len > 0 and res.rows[0].getIdxBool(0);\n\
         \x20       }\n\
         \x20       const conn = self.pg_pool.acquire() catch return false;\n\
         \x20       defer self.pg_pool.release(conn);\n\
         \x20       const res = conn.query(arena, sql, params) catch return false;\n\
         \x20       return res.rows.len > 0 and res.rows[0].getIdxBool(0);\n\
         \x20   }\n\n\
         \x20   pub fn claimIdempotency(self: *Runtime, arena: Allocator, scope: []const u8, ik: []const u8) pg.PgError!bool {\n\
         \x20       const conn = try self.pg_pool.acquire();\n\
         \x20       defer self.pg_pool.release(conn);\n\
         \x20       const res = try conn.query(arena, \"INSERT INTO \\\"idempotency_keys\\\" (\\\"scope_name\\\", \\\"idem_key\\\", \\\"status\\\") VALUES ($1, $2, 'inflight') ON CONFLICT (\\\"scope_name\\\", \\\"idem_key\\\") DO NOTHING RETURNING 1\", &.{ scope, ik });\n\
         \x20       return res.rows.len > 0;\n\
         \x20   }\n\n\
         \x20   pub fn releaseIdempotency(self: *Runtime, arena: Allocator, scope: []const u8, ik: []const u8) void {\n\
         \x20       const conn = self.pg_pool.acquire() catch return;\n\
         \x20       defer self.pg_pool.release(conn);\n\
         \x20       _ = conn.query(arena, \"DELETE FROM \\\"idempotency_keys\\\" WHERE \\\"scope_name\\\" = $1 AND \\\"idem_key\\\" = $2\", &.{ scope, ik }) catch {};\n\
         \x20   }\n\n\
         \x20   pub fn completeIdempotency(self: *Runtime, arena: Allocator, scope: []const u8, ik: []const u8, outcome_name: []const u8) void {\n\
         \x20       const conn = self.pg_pool.acquire() catch return;\n\
         \x20       defer self.pg_pool.release(conn);\n\
         \x20       _ = conn.query(arena, \"UPDATE \\\"idempotency_keys\\\" SET \\\"status\\\" = 'done', \\\"outcome\\\" = $3 WHERE \\\"scope_name\\\" = $1 AND \\\"idem_key\\\" = $2\", &.{ scope, ik, outcome_name }) catch {};\n\
         \x20   }\n\n\
         \x20   pub fn acquireAdvisoryLock(self: *Runtime, arena: Allocator, lock_key: []const u8) ?*pg.PgConn {\n\
         \x20       const conn = self.pg_pool.acquire() catch return null;\n\
         \x20       _ = conn.query(arena, \"SELECT pg_advisory_lock(hashtext($1))\", &.{lock_key}) catch {\n\
         \x20           self.pg_pool.release(conn);\n\
         \x20           return null;\n\
         \x20       };\n\
         \x20       return conn;\n\
         \x20   }\n\n\
         \x20   pub fn releaseAdvisoryLock(self: *Runtime, arena: Allocator, conn: *pg.PgConn, lock_key: []const u8) void {\n\
         \x20       _ = conn.query(arena, \"SELECT pg_advisory_unlock(hashtext($1))\", &.{lock_key}) catch {\n\
         \x20           conn.broken = true;\n\
         \x20       };\n\
         \x20       self.pg_pool.release(conn);\n\
         \x20   }\n\n",
    );

    if has_db_rules {
        out.push_str(
            "    pub fn validateDbRules(self: *Runtime, arena: Allocator, tx_conn: *pg.PgConn) bool {\n",
        );
        let rctx = ExprCtx {
            vars: &[],
            tx_conn_expr: "tx_conn",
            caller_actor_expr: "\"\"",
            jwt_groups_expr: "&.{}",
            ov_var: None,
        };
        for re in db_rule_exprs {
            let cond = emit_bool_expr(re, &rctx, spec);
            out.push_str(&format!("        if (!({})) return false;\n", cond));
        }
        out.push_str("        return true;\n    }\n\n");
    }

    // Relation checks (reusing `tx_conn` when inside a transaction to prevent pool deadlock!)
    for rel in &spec.relations {
        let rsn = fn_slug(&rel.name);
        let tbl = format!("\\\"rel_{}\\\"", sql_raw_ident(&rel.name));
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
        emit_http_call_method(spec, act, &mut *out);
    }

    // Compiled Actions (`action_*`)
    for act in &spec.actions {
        emit_zig_action(spec, has_db_rules, act, out);
    }

    // Outbox relay + Event handlers + heap-safe AMQP consumers
    if has_events {
        emit_outbox_and_event_runtime(spec, has_db_rules, out);
    }

    // HTTP Request Router (`handleHttp`)
    emit_zig_http_router(spec, out);

    out.push_str("};\n\n");
}

fn emit_http_call_method(spec: &Spec, act: &ActionDecl, out: &mut String) {
    let asn = fn_slug(&act.name);
    let ap = act_type_prefix(spec, &act.name);
    let sys_field = act
        .system_idx
        .map(|si| zig_sys_field(&spec.systems[si].name))
        .unwrap_or_else(|| "default_base".to_string());

    let mut params_sig = vec![
        "self: *Runtime".to_string(),
        "arena: Allocator".to_string(),
        "tc: *const TraceCtx".to_string(),
    ];
    let mut param_vars = Vec::new();
    for (pi, p) in act.params.iter().enumerate() {
        let pn = format!("p_{}_{}", pi, to_snake_raw(&p._name));
        params_sig.push(format!("{}: {}", pn, zig_param_type(spec, &p.ty, false)));
        param_vars.push((&p._name, pn, &p.ty));
    }

    out.push_str(&format!(
        "    pub fn httpCall_{}({}) {}Result {{\n",
        asn,
        params_sig.join(", "),
        ap
    ));
    let mut discards = vec!["&self".to_string(), "arena".to_string(), "tc".to_string()];
    for (_, pn, _) in &param_vars {
        discards.push(pn.clone());
    }
    out.push_str(&format!("        _ = .{{ {} }};\n", discards.join(", ")));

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

    // Build URL with RFC 3986 percent-encoded `{param}` segments (and query string for GET/DELETE non-path params!)
    let mut used_in_path = HashSet::new();
    out.push_str(&format!(
        "        var __url_w: Io.Writer.Allocating = .init(arena);\n\
         \x20       __url_w.writer.writeAll(std.mem.trimEnd(u8, self.urls.{}, \"/\")) catch return .{{ .outcome = .ResourceUnavailable }};\n",
        sys_field
    ));
    if !http_path.is_empty() {
        let mut rest = http_path;
        while let Some(open) = rest.find('{') {
            let prefix = &rest[..open];
            if !prefix.is_empty() {
                out.push_str(&format!(
                    "        __url_w.writer.writeAll({}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                    zig_str_lit(prefix)
                ));
            }
            if let Some(close) = rest[open..].find('}') {
                let pname = &rest[open + 1..open + close];
                if let Some((_, pn, pty)) = param_vars.iter().find(|(n, _, _)| **n == pname) {
                    used_in_path.insert(pname.to_string());
                    match pty {
                        ValueType::Int => out.push_str(&format!(
                            "        __url_w.writer.print(\"{{d}}\", .{{ {} }}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                            pn
                        )),
                        ValueType::Bool => out.push_str(&format!(
                            "        __url_w.writer.writeAll(if ({}) \"true\" else \"false\") catch return .{{ .outcome = .ResourceUnavailable }};\n",
                            pn
                        )),
                        ValueType::Resource { .. } => out.push_str(&format!(
                            "        writeUrlPathSeg(&__url_w.writer, {}.id) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                            pn
                        )),
                        ValueType::State { .. } => out.push_str(&format!(
                            "        writeUrlPathSeg(&__url_w.writer, {}.asStr()) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                            pn
                        )),
                        _ => out.push_str(&format!(
                            "        writeUrlPathSeg(&__url_w.writer, {}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                            pn
                        )),
                    }
                } else {
                    out.push_str(&format!(
                        "        __url_w.writer.writeAll({}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                        zig_str_lit(pname)
                    ));
                }
                rest = &rest[open + close + 1..];
            } else {
                break;
            }
        }
        if !rest.is_empty() {
            out.push_str(&format!(
                "        __url_w.writer.writeAll({}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                zig_str_lit(rest)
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
                    "        __url_w.writer.writeAll({}) catch return .{{ .outcome = .ResourceUnavailable }};\n\
                     \x20       writeUrlPathSeg(&__url_w.writer, {}) catch return .{{ .outcome = .ResourceUnavailable }};\n\
                     \x20       __url_w.writer.writeByte('=') catch return .{{ .outcome = .ResourceUnavailable }};\n",
                    zig_str_lit(sep),
                    zig_str_lit(pname)
                ));
                match pty {
                    ValueType::Int => out.push_str(&format!(
                        "        __url_w.writer.print(\"{{d}}\", .{{ {} }}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                        pn
                    )),
                    ValueType::Bool => out.push_str(&format!(
                        "        __url_w.writer.writeAll(if ({}) \"true\" else \"false\") catch return .{{ .outcome = .ResourceUnavailable }};\n",
                        pn
                    )),
                    ValueType::Resource { .. } => out.push_str(&format!(
                        "        writeUrlPathSeg(&__url_w.writer, {}.id) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                        pn
                    )),
                    ValueType::State { .. } => out.push_str(&format!(
                        "        writeUrlPathSeg(&__url_w.writer, {}.asStr()) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                        pn
                    )),
                    _ => out.push_str(&format!(
                        "        writeUrlPathSeg(&__url_w.writer, {}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                        pn
                    )),
                }
            }
        }
    } else {
        out.push_str(&format!(
            "        __url_w.writer.writeAll({}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
            zig_str_lit(&format!("/actions/{}", act.name))
        ));
    }
    out.push_str("        const url = __url_w.written();\n");

    // Build properly escaped JSON payload for POST/PUT/PATCH
    if has_body {
        out.push_str("        var pw: Io.Writer.Allocating = .init(arena);\n");
        out.push_str("        pw.writer.writeByte('{') catch return .{ .outcome = .ResourceUnavailable };\n");
        for (pi, (pname, pn, pty)) in param_vars.iter().enumerate() {
            if pi > 0 {
                out.push_str("        pw.writer.writeByte(',') catch return .{ .outcome = .ResourceUnavailable };\n");
            }
            out.push_str(&format!(
                "        writeJsonStr(&pw.writer, {}) catch return .{{ .outcome = .ResourceUnavailable }};\n\
                 \x20       pw.writer.writeByte(':') catch return .{{ .outcome = .ResourceUnavailable }};\n",
                zig_str_lit(pname)
            ));
            match pty {
                ValueType::Int => out.push_str(&format!(
                    "        pw.writer.print(\"{{d}}\", .{{ {} }}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                    pn
                )),
                ValueType::Bool => out.push_str(&format!(
                    "        pw.writer.writeAll(if ({}) \"true\" else \"false\") catch return .{{ .outcome = .ResourceUnavailable }};\n",
                    pn
                )),
                ValueType::Resource { .. } => out.push_str(&format!(
                    "        writeJsonStr(&pw.writer, {}.id) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                    pn
                )),
                ValueType::State { .. } => out.push_str(&format!(
                    "        writeJsonStr(&pw.writer, {}.asStr()) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                    pn
                )),
                _ => out.push_str(&format!(
                    "        writeJsonStr(&pw.writer, {}) catch return .{{ .outcome = .ResourceUnavailable }};\n",
                    pn
                )),
            }
        }
        out.push_str("        pw.writer.writeByte('}') catch return .{ .outcome = .ResourceUnavailable };\n");
        out.push_str("        const payload: ?[]const u8 = pw.written();\n");
    } else {
        out.push_str("        const payload: ?[]const u8 = null;\n");
    }

    let first_fault = act.branches.iter().find_map(|b| match &b.category {
        ErrorCategory::Fault(_) => Some(zig_enum_member(b.category.as_str())),
        _ => None,
    });
    let fault_outcome = first_fault.unwrap_or_else(|| "RuleViolation".to_string());

    out.push_str(&format!(
        "        const resp_cap = arena.alloc(u8, 1024 * 1024) catch return .{{ .outcome = .ResourceUnavailable }};\n\
         \x20       var resp_w = Io.Writer.fixed(resp_cap);\n\
         \x20       const caller_sys = {};\n\
         \x20       const res = self.http_client.fetch(.{{\n\
         \x20           .location = .{{ .url = url }},\n\
         \x20           .method = {},\n\
         \x20           .payload = payload,\n\
         \x20           .headers = .{{ .content_type = .{{ .override = \"application/json\" }} }},\n\
         \x20           .extra_headers = &.{{ .{{ .name = \"traceparent\", .value = tc.headerStr() }}, .{{ .name = \"x-actor\", .value = caller_sys }} }},\n\
         \x20           .response_writer = &resp_w,\n\
         \x20       }}) catch return .{{ .outcome = .ResourceUnavailable }};\n\
         \x20       const resp_bytes = resp_w.buffered();\n\
         \x20       var parsed_obj: ?std.json.ObjectMap = null;\n\
         \x20       if (resp_bytes.len > 0) {{\n\
         \x20           if (std.json.parseFromSlice(std.json.Value, arena, resp_bytes, .{{}})) |jp| {{\n\
         \x20               if (jp.value == .object) parsed_obj = jp.value.object;\n\
         \x20           }} else |_| {{}}\n\
         \x20       }}\n\
         \x20       const code = @intFromEnum(res.status);\n\
         \x20       if (code >= 200 and code < 300) {{\n",
        if let Some(si) = act.system_idx {
            format!("SYSTEM_{}", to_screaming(&spec.systems[si].name))
        } else {
            "SERVICE_NAME".to_string()
        },
        zig_method
    ));

    if let Some(ref rt) = act.return_type {
        let zty = zig_value_type(spec, rt, true);
        out.push_str(&format!("            var ret_val: ?{} = null;\n", zty));
        out.push_str("            if (parsed_obj) |obj| {\n                if (obj.get(\"value\")) |vv| {\n");
        match rt {
            ValueType::Int => out.push_str(
                "                    if (vv == .integer) ret_val = vv.integer else if (vv == .string) ret_val = std.fmt.parseInt(i64, vv.string, 10) catch null;\n",
            ),
            ValueType::Bool => out.push_str("                    if (vv == .bool) ret_val = vv.bool;\n"),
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
        out.push_str("            return .{ .outcome = .Ok, .value = ret_val };\n        }\n");
    } else {
        out.push_str("            return .{ .outcome = .Ok };\n        }\n");
    }

    out.push_str(&format!(
        "        if (parsed_obj) |obj| {{\n\
         \x20           if (obj.get(\"outcome\")) |ov| {{\n\
         \x20               if (ov == .string) {{\n\
         \x20                   if ({}Outcome.fromStr(ov.string)) |exact| return .{{ .outcome = exact }};\n\
         \x20               }}\n\
         \x20           }}\n\
         \x20       }}\n\
         \x20       if (code == 401 or code == 403) return .{{ .outcome = .Unauthorized }};\n\
         \x20       if (code == 404) return .{{ .outcome = .NotFound }};\n\
         \x20       if (code == 409) return .{{ .outcome = .ConcurrencyConflict }};\n\
         \x20       if (code == 408 or code == 504) return .{{ .outcome = .Timeout }};\n\
         \x20       if (code == 422 or code == 400 or code == 402) return .{{ .outcome = .{} }};\n\
         \x20       return .{{ .outcome = .ResourceUnavailable }};\n\
         \x20   }}\n\n",
        ap, fault_outcome
    ));
}

fn emit_outbox_and_event_runtime(spec: &Spec, has_db_rules: bool, out: &mut String) {
    out.push_str(
        "    pub fn runOutboxRelay(self: *Runtime) void {\n\
         \x20       while (!self.draining.load(.monotonic)) {\n\
         \x20           var arena = std.heap.ArenaAllocator.init(self.gpa);\n\
         \x20           const a = arena.allocator();\n\
         \x20           var published: usize = 0;\n\
         \x20           if (self.pg_pool.acquire()) |conn| {\n\
         \x20               defer self.pg_pool.release(conn);\n\
         \x20               if (conn.simpleQuery(\"BEGIN\")) |_| {\n\
         \x20                   if (conn.query(a, \"SELECT \\\"id\\\", \\\"event_name\\\", \\\"payload_json\\\"::text FROM \\\"outbox_events\\\" WHERE \\\"published_at\\\" IS NULL ORDER BY \\\"id\\\" LIMIT 64 FOR UPDATE SKIP LOCKED\", &.{})) |res| {\n\
         \x20                       for (res.rows) |row| {\n\
         \x20                           const oid = row.getIdxStr(0);\n\
         \x20                           const ev_name = row.getIdxStr(1);\n\
         \x20                           const payload_json = row.getIdxStr(2);\n\
         \x20                           var body: []const u8 = payload_json;\n\
         \x20                           var tp: ?[]const u8 = null;\n\
         \x20                           if (std.json.parseFromSlice(std.json.Value, a, payload_json, .{})) |parsed| {\n\
         \x20                               if (parsed.value == .object) {\n\
         \x20                                   if (parsed.value.object.get(\"payload\")) |pv| if (pv == .string) { body = pv.string; };\n\
         \x20                                   if (parsed.value.object.get(\"traceparent\")) |tv| if (tv == .string) { tp = tv.string; };\n\
         \x20                               }\n\
         \x20                           } else |_| {}\n\
         \x20                           if (self.amqp_client.publish(ev_name, body, tp)) |_| {\n\
         \x20                               _ = conn.query(a, \"UPDATE \\\"outbox_events\\\" SET \\\"published_at\\\" = NOW() WHERE \\\"id\\\" = $1::bigint\", &.{oid}) catch {};\n\
         \x20                               _ = self.metrics.outbox_published.fetchAdd(1, .monotonic);\n\
         \x20                               published += 1;\n\
         \x20                           } else |_| {}\n\
         \x20                       }\n\
         \x20                   } else |_| {}\n\
         \x20                   _ = conn.simpleQuery(\"COMMIT\") catch {};\n\
         \x20               } else |_| {}\n\
         \x20           } else |_| {}\n\
         \x20           arena.deinit();\n\
         \x20           if (published == 0) {\n\
         \x20               self.io.sleep(Io.Duration.fromMilliseconds(20), .awake) catch {};\n\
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
         \x20       ack_buf: [64]AckMsg = undefined,\n\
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
         \x20   };\n\n\
         \x20   /// Shared M:N work-stealing event runtime: N RabbitMQ queue readers (prefetch=32)\n\
         \x20   /// push deliveries into one shared Io.Queue(EventJob), drained concurrently by M workers.\n\
         \x20   /// Ack queues live on `Runtime.consumer_sessions` (heap-owned, never stack UAF!) and\n\
         \x20   /// carry `conn_gen` so stale acks from an older AMQP connection are safely ignored.\n\
         \x20   pub fn runEventWorker(self: *Runtime, job_q: *Io.Queue(EventJob)) void {\n\
         \x20       while (!self.draining.load(.monotonic)) {\n\
         \x20           const job = job_q.getOneUncancelable(self.io) catch break;\n\
         \x20           defer self.gpa.free(job.body);\n\
         \x20           defer if (job.traceparent) |tp| self.gpa.free(tp);\n\
         \x20           var arena = std.heap.ArenaAllocator.init(self.gpa);\n\
         \x20           defer arena.deinit();\n\
         \x20           _ = self.metrics.events_inflight.fetchAdd(1, .monotonic);\n\
         \x20           const ok = self.dispatchEvent(arena.allocator(), job.queue_name, job.body, job.traceparent);\n\
         \x20           _ = self.metrics.events_inflight.fetchSub(1, .monotonic);\n\
         \x20           if (ok) _ = self.metrics.events_ok.fetchAdd(1, .monotonic) else _ = self.metrics.events_err.fetchAdd(1, .monotonic);\n\
         \x20           if (job.session_idx < self.consumer_sessions.len) {\n\
         \x20               self.consumer_sessions[job.session_idx].ack_q.putOneUncancelable(self.io, .{\n\
         \x20                   .conn_gen = job.conn_gen,\n\
         \x20                   .delivery_tag = job.delivery_tag,\n\
         \x20                   .ok = ok,\n\
         \x20               }) catch {};\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\n\
         \x20   pub fn runEventConsumer(self: *Runtime, session_idx: usize, queue_name: []const u8, job_q: *Io.Queue(EventJob)) void {\n\
         \x20       const sess = &self.consumer_sessions[session_idx];\n\
         \x20       while (!self.draining.load(.monotonic)) {\n\
         \x20           const conn = amqp.AmqpConn.connect(self.gpa, self.amqp_client.url) catch {\n\
         \x20               self.io.sleep(Io.Duration.fromMilliseconds(500), .awake) catch {};\n\
         \x20               continue;\n\
         \x20           };\n\
         \x20           defer conn.close();\n\
         \x20           const gen = sess.conn_gen.fetchAdd(1, .monotonic) + 1;\n\
         \x20           conn.basicQos(32) catch continue;\n\
         \x20           conn.basicConsume(queue_name, queue_name) catch continue;\n\
         \x20           while (!self.draining.load(.monotonic)) {\n\
         \x20               var drain_buf: [16]AckMsg = undefined;\n\
         \x20               while (true) {\n\
         \x20                   const n = sess.ack_q.getUncancelable(self.io, &drain_buf, 0) catch break;\n\
         \x20                   if (n == 0) break;\n\
         \x20                   for (drain_buf[0..n]) |a| {\n\
         \x20                       if (a.conn_gen != gen) continue;\n\
         \x20                       if (a.ok) conn.basicAck(a.delivery_tag) catch {} else conn.basicNack(a.delivery_tag) catch {};\n\
         \x20                   }\n\
         \x20               }\n\
         \x20               const maybe_del = conn.nextDeliveryTimeout(self.gpa, 10) catch break;\n\
         \x20               if (maybe_del) |del| {\n\
         \x20                   self.gpa.free(del.routing_key);\n\
         \x20                   job_q.putOneUncancelable(self.io, .{\n\
         \x20                       .queue_name = queue_name,\n\
         \x20                       .session_idx = session_idx,\n\
         \x20                       .conn_gen = gen,\n\
         \x20                       .delivery_tag = del.delivery_tag,\n\
         \x20                       .body = @constCast(del.body),\n\
         \x20                       .traceparent = if (del.traceparent) |tp| @constCast(tp) else null,\n\
         \x20                   }) catch {\n\
         \x20                       self.gpa.free(del.body);\n\
         \x20                       if (del.traceparent) |tp| self.gpa.free(tp);\n\
         \x20                       break;\n\
         \x20                   };\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\n\
         \x20   fn dispatchEvent(self: *Runtime, arena: Allocator, ev_name: []const u8, body: []const u8, incoming_tp: ?[]const u8) bool {\n",
    );
    for ev in &spec.events {
        out.push_str(&format!(
            "        if (std.mem.eql(u8, ev_name, {})) return self.handleEvent_{}(arena, body, incoming_tp);\n",
            zig_str_lit(&ev.name),
            fn_slug(&ev.name)
        ));
    }
    out.push_str("        return true;\n    }\n\n");
}

fn emit_embedded_tests(spec: &Spec, out: &mut String) {
    out.push_str(
        "test \"compiled invariants, PII redaction, group closure, state maps, and runtime modules\" {\n\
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
                 \x20   try std.testing.expect(std.mem.indexOf(u8, dbg_{}, \"[REDACTED]\") != null);\n",
                ri, vname, ri, ri
            ));
        }
        for (si, p_opt) in r.state_parent_map.iter().enumerate() {
            if let Some(pi) = p_opt {
                if let (Some(cs), Some(ps)) = (r.states.get(si), r.states.get(*pi)) {
                    out.push_str(&format!(
                        "    try std.testing.expect({}State.{}.matches(.{}));\n",
                        rp,
                        zig_enum_member(cs),
                        zig_enum_member(ps)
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
                    zig_enum_member(&cg.name),
                    zig_enum_member(&ag.name)
                ));
            }
        }
    }

    // Verify `checkGroup` rejects human actor spoofing a group name while honoring `systemGroups`!
    if let Some(first_grp) = spec.groups.first() {
        out.push_str(&format!(
            "    var dummy_rt: Runtime = undefined;\n\
             \x20   try std.testing.expect(!dummy_rt.checkGroup({}, {}, .{}, &.{{}}));\n",
            zig_str_lit(&first_grp.name),
            zig_str_lit(&first_grp.name),
            zig_enum_member(&first_grp.name)
        ));
    }
    for s in &spec.systems {
        for &gi in &s.group_idxs {
            if let Some(g) = spec.groups.get(gi) {
                out.push_str(&format!(
                    "    {{\n        var sys_rt: Runtime = undefined;\n        try std.testing.expect(sys_rt.checkGroup(SYSTEM_{}, \"\", .{}, &.{{}}));\n    }}\n",
                    to_screaming(&s.name),
                    zig_enum_member(&g.name)
                ));
            }
        }
    }

    // Checked arithmetic overflow, JSON/URL encoding, and traceparent hex validation tests
    out.push_str(
        "    {\n\
         \x20       var ov = false;\n\
         \x20       _ = checkedToI64(checkedAdd(@as(i128, std.math.maxInt(i64)), 1, &ov), &ov);\n\
         \x20       try std.testing.expect(ov);\n\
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
         \x20       try std.testing.expectEqualStrings(\"id/with space?x=1\", percentDecode(a, uw.written(), false));\n\
         \x20   }\n",
    );

    out.push_str("}\n");
}
