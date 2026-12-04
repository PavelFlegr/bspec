//! Official RabbitMQ `librabbitmq-c` bindings for Zig.
//! Supports amqp:// URL parsing, durable topic/direct exchanges, DLX/DLQ queues,
//! publisher confirms, persistent delivery + traceparent headers, and Basic.Consume/Ack/Nack.

const std = @import("std");
const Io = std.Io;
const Allocator = std.mem.Allocator;

const c = @import("rabbitmq_c");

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
};

fn amqpBytes(s: []const u8) c.amqp_bytes_t {
    return .{
        .len = s.len,
        .bytes = if (s.len > 0) @constCast(@ptrCast(s.ptr)) else null,
    };
}

pub const AmqpConn = struct {
    state: c.amqp_connection_state_t,
    gpa: Allocator,
    connected: bool = true,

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
        if (c.amqp_socket_open(sock, info.host, info.port) != 0) {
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
        self.connected = false;
        _ = c.amqp_channel_close(self.state, 1, c.AMQP_REPLY_SUCCESS);
        _ = c.amqp_connection_close(self.state, c.AMQP_REPLY_SUCCESS);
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
    }

    pub fn basicPublish(self: *AmqpConn, exchange: []const u8, routing_key: []const u8, body: []const u8, traceparent: ?[]const u8) AmqpError!void {
        var props: c.amqp_basic_properties_t = std.mem.zeroes(c.amqp_basic_properties_t);
        props._flags = c.AMQP_BASIC_DELIVERY_MODE_FLAG;
        props.delivery_mode = 2; // persistent
        var tp_entry: [1]c.amqp_table_entry_t = undefined;
        if (traceparent) |tp| {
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
            amqpBytes(routing_key),
            0,
            0,
            &props,
            amqpBytes(body),
        );
        if (rc != 0) {
            self.connected = false;
            return AmqpError.ConnectionFailed;
        }
        // Wait for publisher confirm (Basic.Ack or Basic.Nack)
        var frame: c.amqp_frame_t = undefined;
        while (true) {
            const st = c.amqp_simple_wait_frame(self.state, &frame);
            if (st != 0) {
                self.connected = false;
                return AmqpError.ConnectionFailed;
            }
            if (frame.frame_type == c.AMQP_FRAME_METHOD) {
                if (frame.payload.method.id == c.AMQP_BASIC_ACK_METHOD) return;
                if (frame.payload.method.id == c.AMQP_BASIC_NACK_METHOD) return AmqpError.Nacked;
            }
        }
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

    pub fn nextDeliveryTimeout(self: *AmqpConn, alloc: Allocator, timeout_ms: i64) AmqpError!?Delivery {
        c.amqp_maybe_release_buffers(self.state);
        var env: c.amqp_envelope_t = undefined;
        var tv: c.struct_timeval = .{
            .tv_sec = @divTrunc(timeout_ms, 1000),
            .tv_usec = @rem(timeout_ms, 1000) * 1000,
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

        const rk_slice: []const u8 = if (env.routing_key.len > 0 and env.routing_key.bytes != null)
            @as([*]const u8, @ptrCast(env.routing_key.bytes))[0..env.routing_key.len]
        else
            "";
        const body_slice: []const u8 = if (env.message.body.len > 0 and env.message.body.bytes != null)
            @as([*]const u8, @ptrCast(env.message.body.bytes))[0..env.message.body.len]
        else
            "";

        return .{
            .delivery_tag = env.delivery_tag,
            .routing_key = alloc.dupe(u8, rk_slice) catch return AmqpError.OutOfMemory,
            .body = alloc.dupe(u8, body_slice) catch return AmqpError.OutOfMemory,
            .traceparent = null,
        };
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

        const rk_slice: []const u8 = if (env.routing_key.len > 0 and env.routing_key.bytes != null)
            @as([*]const u8, @ptrCast(env.routing_key.bytes))[0..env.routing_key.len]
        else
            "";
        const body_slice: []const u8 = if (env.message.body.len > 0 and env.message.body.bytes != null)
            @as([*]const u8, @ptrCast(env.message.body.bytes))[0..env.message.body.len]
        else
            "";

        return .{
            .delivery_tag = env.delivery_tag,
            .routing_key = arena.dupe(u8, rk_slice) catch return AmqpError.OutOfMemory,
            .body = arena.dupe(u8, body_slice) catch return AmqpError.OutOfMemory,
            .traceparent = null,
        };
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
    mutex: Io.Mutex = .init,
    pub_conn: ?*AmqpConn = null,

    pub fn init(gpa: Allocator, io: Io, url: []const u8, exchange: []const u8) AmqpClient {
        return .{
            .gpa = gpa,
            .io = io,
            .url = url,
            .exchange = exchange,
        };
    }

    pub fn connectAndSetup(self: *AmqpClient, event_queues: []const []const u8) AmqpError!void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        const conn = try AmqpConn.connect(self.gpa, self.url);
        errdefer conn.close();
        try conn.confirmSelect();
        try conn.exchangeDeclare(self.exchange, "topic");
        var dlx_buf: [256]u8 = undefined;
        const dlx = std.fmt.bufPrint(&dlx_buf, "{s}.dlx", .{self.exchange}) catch return AmqpError.OutOfMemory;
        try conn.exchangeDeclare(dlx, "direct");
        for (event_queues) |ev| {
            var dlq_buf: [256]u8 = undefined;
            const dlq = std.fmt.bufPrint(&dlq_buf, "{s}.dlq", .{ev}) catch return AmqpError.OutOfMemory;
            try conn.queueDeclare(dlq, null, null);
            try conn.queueBind(dlq, dlx, ev);
            try conn.queueDeclare(ev, dlx, ev);
            try conn.queueBind(ev, self.exchange, ev);
        }
        self.pub_conn = conn;
    }

    pub fn publish(self: *AmqpClient, routing_key: []const u8, body: []const u8, traceparent: ?[]const u8) AmqpError!void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        if (self.pub_conn == null or !self.pub_conn.?.connected) {
            if (self.pub_conn) |old| old.close();
            const conn = try AmqpConn.connect(self.gpa, self.url);
            errdefer conn.close();
            try conn.confirmSelect();
            self.pub_conn = conn;
        }
        return self.pub_conn.?.basicPublish(self.exchange, routing_key, body, traceparent);
    }

    pub fn isConnected(self: *AmqpClient) bool {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        return self.pub_conn != null and self.pub_conn.?.connected;
    }
};
