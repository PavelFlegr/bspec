//! Official RabbitMQ `librabbitmq-c` bindings for Zig.
//! Supports amqp:// URL parsing, durable topic/direct exchanges, DLX/DLQ queues,
//! bounded-timeout publisher confirms, persistent delivery + traceparent propagation, and Basic.Consume/Ack/Nack.

const std = @import("std");
const Io = std.Io;
const Allocator = std.mem.Allocator;

const c = @import("rabbitmq_c");

const PUBLISH_CONFIRM_TIMEOUT_SEC: isize = 5;

fn dupeZ(a: Allocator, s: []const u8) Allocator.Error![:0]u8 {
    const buf = try a.allocSentinel(u8, s.len, 0);
    @memcpy(buf, s);
    return buf;
}

pub const AmqpError = error{
    ConnectionFailed,
    ProtocolError,
    Nacked,
    OutOfMemory,
};

pub const Delivery = struct {
    delivery_tag: u64,
    routing_key: []const u8,
    body: []const u8,
    traceparent: ?[]const u8,

    pub fn deinit(self: Delivery, alloc: Allocator) void {
        alloc.free(self.routing_key);
        alloc.free(self.body);
        if (self.traceparent) |tp| alloc.free(tp);
    }
};

fn amqpBytes(s: []const u8) c.amqp_bytes_t {
    return .{
        .len = s.len,
        .bytes = if (s.len > 0) @constCast(@ptrCast(s.ptr)) else null,
    };
}

fn amqpBytesSlice(b: c.amqp_bytes_t) []const u8 {
    return if (b.len > 0 and b.bytes != null)
        @as([*]const u8, @ptrCast(b.bytes))[0..b.len]
    else
        "";
}

pub fn extractTraceparent(props: *const c.amqp_basic_properties_t) ?[]const u8 {
    if ((props._flags & c.AMQP_BASIC_HEADERS_FLAG) == 0) return null;
    if (props.headers.num_entries <= 0 or props.headers.entries == null) return null;
    const count: usize = @intCast(props.headers.num_entries);
    const entries = @as([*]const c.amqp_table_entry_t, @ptrCast(props.headers.entries))[0..count];
    for (entries) |entry| {
        if (std.mem.eql(u8, amqpBytesSlice(entry.key), "traceparent")) {
            if (entry.value.kind == c.AMQP_FIELD_KIND_UTF8 or entry.value.kind == c.AMQP_FIELD_KIND_BYTES) {
                const val = amqpBytesSlice(entry.value.value.bytes);
                if (val.len > 0) return val;
            }
        }
    }
    return null;
}

pub const PublishMsg = struct {
    routing_key: []const u8,
    body: []const u8,
    traceparent: ?[]const u8 = null,
};

pub const AmqpConn = struct {
    state: c.amqp_connection_state_t,
    gpa: Allocator,
    connected: bool = true,
    pub_seq: u64 = 0,

    pub fn connect(gpa: Allocator, url: []const u8) AmqpError!*AmqpConn {
        const url_buf = dupeZ(gpa, url) catch return AmqpError.OutOfMemory;
        defer gpa.free(url_buf);

        var info: c.struct_amqp_connection_info = undefined;
        c.amqp_default_connection_info(&info);
        if (c.amqp_parse_url(url_buf.ptr, &info) != 0) {
            return AmqpError.ConnectionFailed;
        }

        const state = c.amqp_new_connection() orelse return AmqpError.OutOfMemory;
        errdefer _ = c.amqp_destroy_connection(state);

        const sock = c.amqp_tcp_socket_new(state) orelse return AmqpError.ConnectionFailed;
        var open_tv: c.struct_timeval = .{ .tv_sec = 5, .tv_usec = 0 };
        if (c.amqp_socket_open_noblock(sock, info.host, info.port, &open_tv) != 0) {
            return AmqpError.ConnectionFailed;
        }

        const login_r = c.amqp_login(
            state,
            info.vhost,
            0,
            131072,
            60,
            c.AMQP_SASL_METHOD_PLAIN,
            info.user,
            info.password,
        );
        if (login_r.reply_type != c.AMQP_RESPONSE_NORMAL) {
            return AmqpError.ConnectionFailed;
        }

        _ = c.amqp_channel_open(state, 1);
        const ch_r = c.amqp_get_rpc_reply(state);
        if (ch_r.reply_type != c.AMQP_RESPONSE_NORMAL) {
            return AmqpError.ConnectionFailed;
        }

        const conn = gpa.create(AmqpConn) catch return AmqpError.OutOfMemory;
        conn.* = .{ .state = state, .gpa = gpa, .connected = true };
        return conn;
    }

    pub fn close(self: *AmqpConn) void {
        if (self.connected) {
            self.connected = false;
            _ = c.amqp_channel_close(self.state, 1, c.AMQP_REPLY_SUCCESS);
            _ = c.amqp_connection_close(self.state, c.AMQP_REPLY_SUCCESS);
        }
        _ = c.amqp_destroy_connection(self.state);
        self.gpa.destroy(self);
    }

    pub fn confirmSelect(self: *AmqpConn) AmqpError!void {
        _ = c.amqp_confirm_select(self.state, 1);
        const r = c.amqp_get_rpc_reply(self.state);
        if (r.reply_type != c.AMQP_RESPONSE_NORMAL) {
            self.connected = false;
            return AmqpError.ProtocolError;
        }
    }

    pub fn exchangeDeclare(self: *AmqpConn, name: []const u8, kind: []const u8) AmqpError!void {
        _ = c.amqp_exchange_declare(
            self.state,
            1,
            amqpBytes(name),
            amqpBytes(kind),
            0, // passive
            1, // durable
            0, // auto_delete
            0, // internal
            c.amqp_empty_table,
        );
        const r = c.amqp_get_rpc_reply(self.state);
        if (r.reply_type != c.AMQP_RESPONSE_NORMAL) {
            self.connected = false;
            return AmqpError.ProtocolError;
        }
    }

    pub fn queueDeclare(self: *AmqpConn, name: []const u8, dlx: ?[]const u8, dlx_rk: ?[]const u8) AmqpError!void {
        var entries: [2]c.amqp_table_entry_t = undefined;
        var num_entries: c_int = 0;
        if (dlx) |d| {
            entries[@intCast(num_entries)] = .{
                .key = amqpBytes("x-dead-letter-exchange"),
                .value = .{ .kind = c.AMQP_FIELD_KIND_UTF8, .value = .{ .bytes = amqpBytes(d) } },
            };
            num_entries += 1;
        }
        if (dlx_rk) |rk| {
            entries[@intCast(num_entries)] = .{
                .key = amqpBytes("x-dead-letter-routing-key"),
                .value = .{ .kind = c.AMQP_FIELD_KIND_UTF8, .value = .{ .bytes = amqpBytes(rk) } },
            };
            num_entries += 1;
        }
        const tbl: c.amqp_table_t = if (num_entries > 0)
            .{ .num_entries = num_entries, .entries = &entries }
        else
            c.amqp_empty_table;

        _ = c.amqp_queue_declare(self.state, 1, amqpBytes(name), 0, 1, 0, 0, tbl);
        const r = c.amqp_get_rpc_reply(self.state);
        if (r.reply_type != c.AMQP_RESPONSE_NORMAL) {
            self.connected = false;
            return AmqpError.ProtocolError;
        }
    }

    pub fn queueBind(self: *AmqpConn, queue: []const u8, exchange: []const u8, routing_key: []const u8) AmqpError!void {
        _ = c.amqp_queue_bind(
            self.state,
            1,
            amqpBytes(queue),
            amqpBytes(exchange),
            amqpBytes(routing_key),
            c.amqp_empty_table,
        );
        const r = c.amqp_get_rpc_reply(self.state);
        if (r.reply_type != c.AMQP_RESPONSE_NORMAL) {
            self.connected = false;
            return AmqpError.ProtocolError;
        }
        self.pub_seq = 0;
    }

    pub fn basicPublish(self: *AmqpConn, exchange: []const u8, routing_key: []const u8, body: []const u8, traceparent: ?[]const u8) AmqpError!void {
        return self.basicPublishBatch(exchange, &.{.{
            .routing_key = routing_key,
            .body = body,
            .traceparent = traceparent,
        }});
    }

    /// Pipelined batch publish with AMQP publisher confirms (handles both individual and
    /// `multiple=1` Basic.Ack frames). Dramatically reduces RabbitMQ disk fsyncs and RTTs.
    pub fn basicPublishBatch(self: *AmqpConn, exchange: []const u8, msgs: []const PublishMsg) AmqpError!void {
        if (msgs.len == 0) return;
        // Process in chunks of at most 256 so the confirm bitset stays on the stack.
        var offset: usize = 0;
        while (offset < msgs.len) {
            const chunk_len = @min(msgs.len - offset, 256);
            try self.basicPublishChunk(exchange, msgs[offset .. offset + chunk_len]);
            offset += chunk_len;
        }
    }

    fn basicPublishChunk(self: *AmqpConn, exchange: []const u8, msgs: []const PublishMsg) AmqpError!void {
        defer c.amqp_maybe_release_buffers(self.state);

        const n = msgs.len;
        const start_seq = self.pub_seq + 1;
        const end_seq = self.pub_seq + n;

        for (msgs) |m| {
            var props: c.amqp_basic_properties_t = std.mem.zeroes(c.amqp_basic_properties_t);
            props._flags = c.AMQP_BASIC_DELIVERY_MODE_FLAG;
            props.delivery_mode = 2; // persistent
            var tp_entry: [1]c.amqp_table_entry_t = undefined;
            if (m.traceparent) |tp| {
                tp_entry[0] = .{
                    .key = amqpBytes("traceparent"),
                    .value = .{ .kind = c.AMQP_FIELD_KIND_UTF8, .value = .{ .bytes = amqpBytes(tp) } },
                };
                props._flags |= c.AMQP_BASIC_HEADERS_FLAG;
                props.headers = .{ .num_entries = 1, .entries = &tp_entry };
            }
            const rc = c.amqp_basic_publish(
                self.state,
                1,
                amqpBytes(exchange),
                amqpBytes(m.routing_key),
                0,
                0,
                &props,
                amqpBytes(m.body),
            );
            if (rc != 0) {
                self.connected = false;
                return AmqpError.ConnectionFailed;
            }
        }

        // Await publisher confirms for every delivery tag in [start_seq, end_seq].
        var acked: [256]bool = @splat(false);
        var confirmed: usize = 0;
        var frame: c.amqp_frame_t = undefined;
        var frames_seen: usize = 0;
        const max_frames: usize = n * 4 + 64;
        while (confirmed < n and frames_seen < max_frames) : (frames_seen += 1) {
            var tv: c.struct_timeval = .{
                .tv_sec = PUBLISH_CONFIRM_TIMEOUT_SEC,
                .tv_usec = 0,
            };
            const st = c.amqp_simple_wait_frame_noblock(self.state, &frame, &tv);
            if (st != 0) {
                self.connected = false;
                return AmqpError.ConnectionFailed;
            }
            if (frame.frame_type == c.AMQP_FRAME_METHOD) {
                if (frame.payload.method.id == c.AMQP_BASIC_ACK_METHOD) {
                    const ack: *const c.amqp_basic_ack_t = @ptrCast(@alignCast(frame.payload.method.decoded));
                    const dtag = ack.delivery_tag;
                    if (ack.multiple != 0) {
                        if (dtag >= start_seq) {
                            const upto = @min(dtag, end_seq);
                            var s = start_seq;
                            while (s <= upto) : (s += 1) {
                                const idx: usize = @intCast(s - start_seq);
                                if (!acked[idx]) {
                                    acked[idx] = true;
                                    confirmed += 1;
                                }
                            }
                        }
                    } else if (dtag >= start_seq and dtag <= end_seq) {
                        const idx: usize = @intCast(dtag - start_seq);
                        if (!acked[idx]) {
                            acked[idx] = true;
                            confirmed += 1;
                        }
                    }
                } else if (frame.payload.method.id == c.AMQP_BASIC_NACK_METHOD) {
                    self.connected = false;
                    return AmqpError.Nacked;
                } else if (frame.payload.method.id == c.AMQP_CHANNEL_CLOSE_METHOD or
                    frame.payload.method.id == c.AMQP_CONNECTION_CLOSE_METHOD)
                {
                    self.connected = false;
                    return AmqpError.ProtocolError;
                }
            }
        }
        if (confirmed < n) {
            self.connected = false;
            return AmqpError.ProtocolError;
        }
        self.pub_seq = end_seq;
    }

    pub fn basicQos(self: *AmqpConn, prefetch_count: u16) AmqpError!void {
        _ = c.amqp_basic_qos(self.state, 1, 0, prefetch_count, 0);
        const r = c.amqp_get_rpc_reply(self.state);
        if (r.reply_type != c.AMQP_RESPONSE_NORMAL) {
            self.connected = false;
            return AmqpError.ProtocolError;
        }
    }

    pub fn basicConsume(self: *AmqpConn, queue: []const u8, tag: []const u8) AmqpError!void {
        _ = c.amqp_basic_consume(
            self.state,
            1,
            amqpBytes(queue),
            amqpBytes(tag),
            0, // no_local
            0, // no_ack
            0, // exclusive
            c.amqp_empty_table,
        );
        const r = c.amqp_get_rpc_reply(self.state);
        if (r.reply_type != c.AMQP_RESPONSE_NORMAL) {
            self.connected = false;
            return AmqpError.ProtocolError;
        }
    }

    fn copyEnvelopeDelivery(alloc: Allocator, env: *const c.amqp_envelope_t) AmqpError!Delivery {
        const rk_slice = amqpBytesSlice(env.routing_key);
        const body_slice = amqpBytesSlice(env.message.body);
        const tp_slice = extractTraceparent(&env.message.properties);

        const rk = alloc.dupe(u8, rk_slice) catch return AmqpError.OutOfMemory;
        errdefer alloc.free(rk);
        const body = alloc.dupe(u8, body_slice) catch return AmqpError.OutOfMemory;
        errdefer alloc.free(body);
        const tp = if (tp_slice) |s| (alloc.dupe(u8, s) catch return AmqpError.OutOfMemory) else null;

        return .{
            .delivery_tag = env.delivery_tag,
            .routing_key = rk,
            .body = body,
            .traceparent = tp,
        };
    }

    pub fn nextDeliveryTimeout(self: *AmqpConn, alloc: Allocator, timeout_ms: i64) AmqpError!?Delivery {
        c.amqp_maybe_release_buffers(self.state);
        var env: c.amqp_envelope_t = undefined;
        const clamped_ms = @max(@as(i64, 0), timeout_ms);
        var tv: c.struct_timeval = .{
            .tv_sec = @intCast(@divTrunc(clamped_ms, 1000)),
            .tv_usec = @intCast(@rem(clamped_ms, 1000) * 1000),
        };
        const r = c.amqp_consume_message(self.state, &env, &tv, 0);
        if (r.reply_type == c.AMQP_RESPONSE_LIBRARY_EXCEPTION and r.library_error == c.AMQP_STATUS_TIMEOUT) {
            return null;
        }
        if (r.reply_type != c.AMQP_RESPONSE_NORMAL) {
            self.connected = false;
            return AmqpError.ConnectionFailed;
        }
        defer c.amqp_destroy_envelope(&env);
        return try copyEnvelopeDelivery(alloc, &env);
    }

    pub fn nextDelivery(self: *AmqpConn, arena: Allocator) AmqpError!Delivery {
        c.amqp_maybe_release_buffers(self.state);
        var env: c.amqp_envelope_t = undefined;
        const r = c.amqp_consume_message(self.state, &env, null, 0);
        if (r.reply_type != c.AMQP_RESPONSE_NORMAL) {
            self.connected = false;
            return AmqpError.ConnectionFailed;
        }
        defer c.amqp_destroy_envelope(&env);
        return try copyEnvelopeDelivery(arena, &env);
    }

    pub fn basicAck(self: *AmqpConn, delivery_tag: u64) AmqpError!void {
        if (c.amqp_basic_ack(self.state, 1, delivery_tag, 0) != 0) {
            self.connected = false;
            return AmqpError.ConnectionFailed;
        }
    }

    pub fn basicNack(self: *AmqpConn, delivery_tag: u64) AmqpError!void {
        if (c.amqp_basic_nack(self.state, 1, delivery_tag, 0, 0) != 0) {
            self.connected = false;
            return AmqpError.ConnectionFailed;
        }
    }
};

pub const AmqpClient = struct {
    gpa: Allocator,
    io: Io,
    url: []const u8,
    exchange: []const u8,
    event_queues: []const []const u8 = &.{},
    mutex: Io.Mutex = .init,
    pub_conn: ?*AmqpConn = null,
    topology_ready: std.atomic.Value(bool) = .init(false),

    pub fn init(gpa: Allocator, io: Io, url: []const u8, exchange: []const u8, event_queues: []const []const u8) AmqpClient {
        return .{
            .gpa = gpa,
            .io = io,
            .url = url,
            .exchange = exchange,
            .event_queues = event_queues,
        };
    }

    pub fn deinit(self: *AmqpClient) void {
        self.mutex.lockUncancelable(self.io);
        if (self.pub_conn) |conn| {
            conn.close();
            self.pub_conn = null;
        }
        self.mutex.unlock(self.io);
    }

    fn setupLocked(self: *AmqpClient, event_queues: []const []const u8) AmqpError!void {
        self.topology_ready.store(false, .release);
        if (self.pub_conn) |old| {
            old.close();
            self.pub_conn = null;
        }

        const conn = try AmqpConn.connect(self.gpa, self.url);
        errdefer conn.close();
        try conn.confirmSelect();
        try conn.exchangeDeclare(self.exchange, "topic");

        const dlx = std.fmt.allocPrint(self.gpa, "{s}.dlx", .{self.exchange}) catch return AmqpError.OutOfMemory;
        defer self.gpa.free(dlx);
        try conn.exchangeDeclare(dlx, "direct");

        for (event_queues) |ev| {
            const dlq = std.fmt.allocPrint(self.gpa, "{s}.dlq", .{ev}) catch return AmqpError.OutOfMemory;
            defer self.gpa.free(dlq);
            try conn.queueDeclare(dlq, null, null);
            try conn.queueBind(dlq, dlx, ev);
            try conn.queueDeclare(ev, dlx, ev);
            try conn.queueBind(ev, self.exchange, ev);
        }
        self.pub_conn = conn;
        self.event_queues = event_queues;
        self.topology_ready.store(true, .release);
    }

    pub fn connectAndSetup(self: *AmqpClient, event_queues: []const []const u8) AmqpError!void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        try self.setupLocked(event_queues);
    }

    pub fn publish(self: *AmqpClient, routing_key: []const u8, body: []const u8, traceparent: ?[]const u8) AmqpError!void {
        return self.publishBatch(&.{.{
            .routing_key = routing_key,
            .body = body,
            .traceparent = traceparent,
        }});
    }

    pub fn publishBatch(self: *AmqpClient, msgs: []const PublishMsg) AmqpError!void {
        if (msgs.len == 0) return;
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        // Re-declare full topology (exchange, DLX, DLQs, queues, and bindings) whenever
        // `topology_ready` was cleared or the publisher connection dropped, so an ephemeral
        // broker restart never silently drops published events as unroutable.
        if (!self.topology_ready.load(.acquire) or self.pub_conn == null or !self.pub_conn.?.connected) {
            try self.setupLocked(self.event_queues);
        }
        self.pub_conn.?.basicPublishBatch(self.exchange, msgs) catch |err| {
            self.topology_ready.store(false, .release);
            return err;
        };
    }

    pub fn isConnected(self: *AmqpClient) bool {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        return self.topology_ready.load(.acquire) and self.pub_conn != null and self.pub_conn.?.connected;
    }
};

test "AMQP traceparent extraction from BasicProperties headers" {
    var entry: [2]c.amqp_table_entry_t = .{
        .{
            .key = amqpBytes("x-other"),
            .value = .{ .kind = c.AMQP_FIELD_KIND_UTF8, .value = .{ .bytes = amqpBytes("ignored") } },
        },
        .{
            .key = amqpBytes("traceparent"),
            .value = .{ .kind = c.AMQP_FIELD_KIND_UTF8, .value = .{ .bytes = amqpBytes("00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01") } },
        },
    };
    var props: c.amqp_basic_properties_t = std.mem.zeroes(c.amqp_basic_properties_t);
    try std.testing.expectEqual(@as(?[]const u8, null), extractTraceparent(&props));

    props._flags = c.AMQP_BASIC_HEADERS_FLAG;
    props.headers = .{ .num_entries = 2, .entries = &entry };
    try std.testing.expectEqualStrings(
        "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01",
        extractTraceparent(&props).?,
    );
}
