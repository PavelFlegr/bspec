//! Pure-Zig OIDC / JWT + JWKS verifier using `std.crypto` and `std.http.Client`.
//! Supports RS256/RS384/RS512, PS256/PS384/PS512, EdDSA (Ed25519), ES256 (P-256),
//! ES384 (P-384), HS256, OIDC discovery, JWKS caching + rotation/eviction,
//! exp/nbf/iss/aud checks, JWK `use`/`alg` enforcement, and dot-path claims.

const std = @import("std");
const Io = std.Io;
const Allocator = std.mem.Allocator;

pub const MAX_JWKS_RESPONSE_BYTES: usize = 1024 * 1024; // 1 MiB

pub const JwtAlg = enum {
    RS256,
    RS384,
    RS512,
    PS256,
    PS384,
    PS512,
    EdDSA,
    ES256,
    ES384,
    HS256,

    pub fn parse(s: []const u8) ?JwtAlg {
        if (std.mem.eql(u8, s, "RS256")) return .RS256;
        if (std.mem.eql(u8, s, "RS384")) return .RS384;
        if (std.mem.eql(u8, s, "RS512")) return .RS512;
        if (std.mem.eql(u8, s, "PS256")) return .PS256;
        if (std.mem.eql(u8, s, "PS384")) return .PS384;
        if (std.mem.eql(u8, s, "PS512")) return .PS512;
        if (std.mem.eql(u8, s, "EdDSA")) return .EdDSA;
        if (std.mem.eql(u8, s, "ES256")) return .ES256;
        if (std.mem.eql(u8, s, "ES384")) return .ES384;
        if (std.mem.eql(u8, s, "HS256")) return .HS256;
        return null;
    }
};

pub const KeyMaterial = union(enum) {
    rsa: struct { n: []const u8, e: []const u8 },
    ed25519: [32]u8,
    ec_p256: [65]u8, // uncompressed SEC1: 0x04 || x(32) || y(32)
    ec_p384: [97]u8, // uncompressed SEC1: 0x04 || x(48) || y(48)
    oct: []const u8,
};

pub const JwkKey = struct {
    material: KeyMaterial,
    alg: ?JwtAlg = null,

    pub fn deinit(self: JwkKey, gpa: Allocator) void {
        switch (self.material) {
            .rsa => |r| {
                gpa.free(r.n);
                gpa.free(r.e);
            },
            .oct => |k| gpa.free(k),
            .ed25519, .ec_p256, .ec_p384 => {},
        }
    }

    pub fn clone(self: JwkKey, alloc: Allocator) Allocator.Error!JwkKey {
        const mat: KeyMaterial = switch (self.material) {
            .rsa => |r| blk: {
                const n = try alloc.dupe(u8, r.n);
                errdefer alloc.free(n);
                const e = try alloc.dupe(u8, r.e);
                break :blk .{ .rsa = .{ .n = n, .e = e } };
            },
            .oct => |k| .{ .oct = try alloc.dupe(u8, k) },
            .ed25519 => |b| .{ .ed25519 = b },
            .ec_p256 => |b| .{ .ec_p256 = b },
            .ec_p384 => |b| .{ .ec_p384 = b },
        };
        return .{ .material = mat, .alg = self.alg };
    }

    fn parseFromJsonInner(gpa: Allocator, obj: std.json.ObjectMap) !JwkKey {
        // RFC 7517 §4.2: if "use" is present, only "sig" keys may verify JWT signatures.
        if (obj.get("use")) |use_val| {
            if (use_val != .string or !std.mem.eql(u8, use_val.string, "sig")) {
                return error.InvalidKeyUse;
            }
        }
        // RFC 7517 §4.4: if "alg" is present on the JWK, record it and enforce match with JWT header alg.
        var key_alg: ?JwtAlg = null;
        if (obj.get("alg")) |alg_val| {
            if (alg_val != .string) return error.InvalidKeyAlg;
            key_alg = JwtAlg.parse(alg_val.string) orelse return error.UnsupportedKeyAlg;
        }

        const kty = getStr(obj, "kty") orelse return error.MissingKty;
        if (std.mem.eql(u8, kty, "RSA")) {
            const n_b64 = getStr(obj, "n") orelse return error.MissingModulus;
            const e_b64 = getStr(obj, "e") orelse return error.MissingExponent;
            const n = try decodeB64UrlAlloc(gpa, n_b64);
            errdefer gpa.free(n);
            if (n.len == 0 or n[0] == 0) return error.NonCanonicalModulus;
            const e = try decodeB64UrlAlloc(gpa, e_b64);
            errdefer gpa.free(e);
            return .{ .material = .{ .rsa = .{ .n = n, .e = e } }, .alg = key_alg };
        } else if (std.mem.eql(u8, kty, "OKP")) {
            const crv = getStr(obj, "crv") orelse return error.MissingCrv;
            if (!std.mem.eql(u8, crv, "Ed25519")) return error.UnsupportedCrv;
            const xb = decodeB64UrlStack(32, getStr(obj, "x") orelse return error.MissingCoord) orelse return error.InvalidCoord;
            return .{ .material = .{ .ed25519 = xb }, .alg = key_alg };
        } else if (std.mem.eql(u8, kty, "EC")) {
            const crv = getStr(obj, "crv") orelse return error.MissingCrv;
            if (std.mem.eql(u8, crv, "P-256")) {
                const x = decodeB64UrlStack(32, getStr(obj, "x") orelse return error.MissingCoord) orelse return error.InvalidCoord;
                const y = decodeB64UrlStack(32, getStr(obj, "y") orelse return error.MissingCoord) orelse return error.InvalidCoord;
                var sec1: [65]u8 = undefined;
                sec1[0] = 0x04;
                @memcpy(sec1[1..33], &x);
                @memcpy(sec1[33..65], &y);
                return .{ .material = .{ .ec_p256 = sec1 }, .alg = key_alg };
            } else if (std.mem.eql(u8, crv, "P-384")) {
                const x = decodeB64UrlStack(48, getStr(obj, "x") orelse return error.MissingCoord) orelse return error.InvalidCoord;
                const y = decodeB64UrlStack(48, getStr(obj, "y") orelse return error.MissingCoord) orelse return error.InvalidCoord;
                var sec1: [97]u8 = undefined;
                sec1[0] = 0x04;
                @memcpy(sec1[1..49], &x);
                @memcpy(sec1[49..97], &y);
                return .{ .material = .{ .ec_p384 = sec1 }, .alg = key_alg };
            }
            return error.UnsupportedCrv;
        } else if (std.mem.eql(u8, kty, "oct")) {
            const k = getStr(obj, "k") orelse return error.MissingSecret;
            const dec = try decodeB64UrlAlloc(gpa, k);
            return .{ .material = .{ .oct = dec }, .alg = key_alg };
        }
        return error.UnsupportedKty;
    }

    pub fn fromJson(gpa: Allocator, obj: std.json.ObjectMap) ?JwkKey {
        return parseFromJsonInner(gpa, obj) catch null;
    }

    pub fn verify(self: JwkKey, alg: JwtAlg, msg: []const u8, sig: []const u8) bool {
        if (self.alg) |expected_alg| {
            if (expected_alg != alg) return false;
        }
        switch (alg) {
            .RS256, .RS384, .RS512, .PS256, .PS384, .PS512 => switch (self.material) {
                .rsa => |r| {
                    if (r.n.len == 0 or r.n[0] == 0) return false;
                    // Reject signatures whose length does not match the RSA modulus byte length
                    // before instantiating fixed-size RSA verification (prevents emLen assertion/UB).
                    if (sig.len != r.n.len) return false;
                    const rsa = std.crypto.Certificate.rsa;
                    const pk = rsa.PublicKey.fromBytes(r.e, r.n) catch return false;
                    const mod_bits = pk.n.bits();
                    if (((mod_bits - 2) / 8) + 1 != sig.len) return false;
                    return switch (sig.len) {
                        256 => verifyRsaSized(256, alg, sig[0..256].*, msg, pk),
                        384 => verifyRsaSized(384, alg, sig[0..384].*, msg, pk),
                        512 => verifyRsaSized(512, alg, sig[0..512].*, msg, pk),
                        else => false,
                    };
                },
                else => return false,
            },
            .EdDSA => switch (self.material) {
                .ed25519 => |pk_bytes| {
                    if (sig.len != 64) return false;
                    const pk = std.crypto.sign.Ed25519.PublicKey.fromBytes(pk_bytes) catch return false;
                    const s = std.crypto.sign.Ed25519.Signature.fromBytes(sig[0..64].*);
                    s.verify(msg, pk) catch return false;
                    return true;
                },
                else => return false,
            },
            .ES256 => switch (self.material) {
                .ec_p256 => |sec1| {
                    if (sig.len != 64) return false;
                    const Ecdsa = std.crypto.sign.ecdsa.EcdsaP256Sha256;
                    const pk = Ecdsa.PublicKey.fromSec1(&sec1) catch return false;
                    const s = Ecdsa.Signature.fromBytes(sig[0..64].*);
                    s.verify(msg, pk) catch return false;
                    return true;
                },
                else => return false,
            },
            .ES384 => switch (self.material) {
                .ec_p384 => |sec1| {
                    if (sig.len != 96) return false;
                    const Ecdsa = std.crypto.sign.ecdsa.EcdsaP384Sha384;
                    const pk = Ecdsa.PublicKey.fromSec1(&sec1) catch return false;
                    const s = Ecdsa.Signature.fromBytes(sig[0..96].*);
                    s.verify(msg, pk) catch return false;
                    return true;
                },
                else => return false,
            },
            .HS256 => switch (self.material) {
                .oct => |secret| {
                    if (sig.len != 32) return false;
                    var mac: [32]u8 = undefined;
                    std.crypto.auth.hmac.sha2.HmacSha256.create(&mac, msg, secret);
                    return std.crypto.timing_safe.eql([32]u8, mac, sig[0..32].*);
                },
                else => return false,
            },
        }
    }
};

fn verifyRsaSized(comptime N: usize, alg: JwtAlg, sig: [N]u8, msg: []const u8, pk: std.crypto.Certificate.rsa.PublicKey) bool {
    const rsa = std.crypto.Certificate.rsa;
    const sha2 = std.crypto.hash.sha2;
    const res = switch (alg) {
        .RS256 => rsa.PKCS1v1_5Signature.verify(N, &sig, msg, pk, sha2.Sha256),
        .RS384 => rsa.PKCS1v1_5Signature.verify(N, &sig, msg, pk, sha2.Sha384),
        .RS512 => rsa.PKCS1v1_5Signature.verify(N, &sig, msg, pk, sha2.Sha512),
        .PS256 => rsa.PSSSignature.verify(N, &sig, msg, pk, sha2.Sha256),
        .PS384 => rsa.PSSSignature.verify(N, &sig, msg, pk, sha2.Sha384),
        .PS512 => rsa.PSSSignature.verify(N, &sig, msg, pk, sha2.Sha512),
        else => return false,
    };
    return if (res) |_| true else |_| false;
}

pub const DEFAULT_ALGORITHMS = [_]JwtAlg{ .RS256, .ES256, .EdDSA };
const JWKS_REFRESH_FAILURE_COOLDOWN_SECS: i64 = 10;
const JWKS_HTTP_TIMEOUT_MS: u64 = 5_000;

pub const OidcConfig = struct {
    enabled: bool = false,
    issuer: ?[]const u8 = null,
    jwks_uri: ?[]const u8 = null,
    audience: ?[]const u8 = null,
    algorithms: []const JwtAlg = &DEFAULT_ALGORITHMS,
    parsed_algs_buf: [10]JwtAlg = undefined,
    parsed_algs_len: u8 = 0,
    has_parsed_algs: bool = false,
    actor_claim: []const u8 = "sub",
    groups_claim: []const u8 = "groups",
    leeway_secs: i64 = 30,
    refresh_secs: i64 = 300,
    dev_allow_x_actor: bool = false,

    pub fn allowedAlgorithms(self: *const OidcConfig) []const JwtAlg {
        if (self.has_parsed_algs) return self.parsed_algs_buf[0..self.parsed_algs_len];
        return self.algorithms;
    }

    pub fn fromEnv(env: *const std.process.Environ.Map) OidcConfig {
        var cfg = OidcConfig{};
        if (env.get("OIDC_ISSUER")) |v| if (v.len > 0) {
            cfg.issuer = v;
        };
        if (env.get("OIDC_JWKS_URI")) |v| if (v.len > 0) {
            cfg.jwks_uri = v;
        };
        if (env.get("OIDC_AUDIENCE")) |v| if (v.len > 0) {
            cfg.audience = v;
        };
        if (env.get("OIDC_ENABLED")) |v| {
            cfg.enabled = std.mem.eql(u8, v, "true") or std.mem.eql(u8, v, "1");
        } else {
            cfg.enabled = cfg.issuer != null or cfg.jwks_uri != null;
        }
        if (env.get("OIDC_ALGORITHMS")) |raw_algs| {
            const trimmed_all = std.mem.trim(u8, raw_algs, " \t");
            if (trimmed_all.len > 0) {
                cfg.has_parsed_algs = true;
                var it = std.mem.splitScalar(u8, trimmed_all, ',');
                while (it.next()) |part| {
                    const tok = std.mem.trim(u8, part, " \t");
                    if (tok.len == 0) continue;
                    if (JwtAlg.parse(tok)) |alg| {
                        var dup = false;
                        for (cfg.parsed_algs_buf[0..cfg.parsed_algs_len]) |existing| {
                            if (existing == alg) {
                                dup = true;
                                break;
                            }
                        }
                        if (!dup and cfg.parsed_algs_len < cfg.parsed_algs_buf.len) {
                            cfg.parsed_algs_buf[cfg.parsed_algs_len] = alg;
                            cfg.parsed_algs_len += 1;
                        }
                    }
                }
            }
        }
        if (env.get("OIDC_ACTOR_CLAIM")) |v| if (v.len > 0) {
            cfg.actor_claim = v;
        };
        if (env.get("OIDC_GROUPS_CLAIM")) |v| if (v.len > 0) {
            cfg.groups_claim = v;
        };
        if (env.get("OIDC_LEEWAY_SECS")) |v| {
            cfg.leeway_secs = std.fmt.parseInt(i64, std.mem.trim(u8, v, " \t"), 10) catch 30;
        }
        if (env.get("OIDC_REFRESH_SECS")) |v| {
            const parsed = std.fmt.parseInt(i64, std.mem.trim(u8, v, " \t"), 10) catch 300;
            cfg.refresh_secs = if (parsed > 0) parsed else 300;
        }
        if (env.get("OIDC_DEV_ALLOW_X_ACTOR")) |v| {
            cfg.dev_allow_x_actor = std.mem.eql(u8, v, "true") or std.mem.eql(u8, v, "1");
        } else {
            cfg.dev_allow_x_actor = !cfg.enabled;
        }
        return cfg;
    }
};

pub const VerifiedToken = struct {
    actor: []const u8,
    group_names: []const []const u8,
};

fn freeKeyMap(gpa: Allocator, map: *std.StringHashMapUnmanaged(JwkKey)) void {
    var it = map.iterator();
    while (it.next()) |entry| {
        gpa.free(entry.key_ptr.*);
        entry.value_ptr.deinit(gpa);
    }
    map.deinit(gpa);
}

fn setClientSocketTimeoutMs(fd: std.posix.socket_t, timeout_ms: u64) void {
    const clamped = if (timeout_ms == 0) @as(u64, 1) else timeout_ms;
    const tv = std.posix.timeval{
        .sec = @intCast(clamped / 1000),
        .usec = @intCast((clamped % 1000) * 1000),
    };
    std.posix.setsockopt(fd, std.posix.SOL.SOCKET, std.posix.SO.RCVTIMEO, std.mem.asBytes(&tv)) catch {};
    std.posix.setsockopt(fd, std.posix.SOL.SOCKET, std.posix.SO.SNDTIMEO, std.mem.asBytes(&tv)) catch {};
}

fn fetchBoundedBody(arena: Allocator, http_client: *std.http.Client, url: []const u8) ![]const u8 {
    const buf = try arena.alloc(u8, MAX_JWKS_RESPONSE_BYTES);
    var body_w = Io.Writer.fixed(buf);
    const uri = try std.Uri.parse(url);
    var req = try http_client.request(.GET, uri, .{});
    defer req.deinit();
    if (req.connection) |conn| {
        setClientSocketTimeoutMs(conn.stream_reader.stream.socket.handle, JWKS_HTTP_TIMEOUT_MS);
    }
    errdefer if (req.connection) |conn| {
        conn.closing = true;
    };
    try req.sendBodiless();
    const redirect_buf = try arena.alloc(u8, 8 * 1024);
    var response = try req.receiveHead(redirect_buf);
    if (response.head.status != .ok) return error.JwksFetchFailed;
    var transfer_buf: [64]u8 = undefined;
    var decompress: std.http.Decompress = undefined;
    const decomp_buf: []u8 = switch (response.head.content_encoding) {
        .identity => &.{},
        .zstd => try arena.alloc(u8, std.compress.zstd.default_window_len),
        .deflate, .gzip => try arena.alloc(u8, std.compress.flate.max_window_len),
        .compress => return error.UnsupportedCompressionMethod,
    };
    const reader = response.readerDecompressing(&transfer_buf, &decompress, decomp_buf);
    _ = reader.streamRemaining(&body_w) catch |err| switch (err) {
        error.WriteFailed => return error.ResponseTooLarge,
        error.ReadFailed => return response.bodyErr() orelse error.JwksFetchFailed,
    };
    return body_w.buffered();
}

pub const OidcVerifier = struct {
    gpa: Allocator,
    io: Io,
    cfg: OidcConfig,
    mutex: Io.Mutex = .init,
    refresh_mutex: Io.Mutex = .init,
    keys: std.StringHashMapUnmanaged(JwkKey) = .empty,
    resolved_jwks_uri: ?[]const u8 = null,
    owns_resolved_jwks_uri: bool = false,
    last_refresh_unix: std.atomic.Value(i64) = .init(0),
    last_attempt_unix: std.atomic.Value(i64) = .init(0),

    pub fn init(gpa: Allocator, io: Io, cfg: OidcConfig) OidcVerifier {
        return .{
            .gpa = gpa,
            .io = io,
            .cfg = cfg,
            .resolved_jwks_uri = cfg.jwks_uri,
            .owns_resolved_jwks_uri = false,
        };
    }

    pub fn deinit(self: *OidcVerifier) void {
        self.mutex.lockUncancelable(self.io);
        freeKeyMap(self.gpa, &self.keys);
        if (self.owns_resolved_jwks_uri) {
            if (self.resolved_jwks_uri) |u| self.gpa.free(u);
            self.resolved_jwks_uri = null;
            self.owns_resolved_jwks_uri = false;
        }
        self.mutex.unlock(self.io);
    }

    pub fn loadJwksJson(self: *OidcVerifier, jwks_bytes: []const u8) !usize {
        var arena = std.heap.ArenaAllocator.init(self.gpa);
        defer arena.deinit();
        const a = arena.allocator();

        const parsed = try std.json.parseFromSlice(std.json.Value, a, jwks_bytes, .{});
        if (parsed.value != .object) return error.InvalidJwks;
        const keys_val = parsed.value.object.get("keys") orelse return error.InvalidJwks;
        if (keys_val != .array) return error.InvalidJwks;

        var new_keys: std.StringHashMapUnmanaged(JwkKey) = .empty;
        errdefer freeKeyMap(self.gpa, &new_keys);

        var count: usize = 0;
        for (keys_val.array.items) |item| {
            if (item != .object) continue;
            const kid = getStr(item.object, "kid") orelse "";
            const key = JwkKey.fromJson(self.gpa, item.object) orelse continue;
            errdefer key.deinit(self.gpa);
            const kid_copy = try self.gpa.dupe(u8, kid);
            errdefer self.gpa.free(kid_copy);

            if (try new_keys.fetchPut(self.gpa, kid_copy, key)) |prev| {
                self.gpa.free(prev.key);
                prev.value.deinit(self.gpa);
            } else {
                count += 1;
            }
        }

        self.mutex.lockUncancelable(self.io);
        var old_keys = self.keys;
        self.keys = new_keys;
        const now_s: i64 = @intCast(@divFloor(Io.Clock.Timestamp.now(self.io, .real).raw.nanoseconds, std.time.ns_per_s));
        self.last_refresh_unix.store(now_s, .release);
        self.last_attempt_unix.store(now_s, .release);
        self.mutex.unlock(self.io);

        freeKeyMap(self.gpa, &old_keys);
        return count;
    }

    fn refreshJwksLocked(self: *OidcVerifier, http_client: *std.http.Client) !usize {
        // Record the attempt timestamp before network I/O so failed refreshes still honor
        // the cooldown window and cannot be amplified by repeated unknown-kid requests.
        const attempt_s: i64 = @intCast(@divFloor(Io.Clock.Timestamp.now(self.io, .real).raw.nanoseconds, std.time.ns_per_s));
        self.last_attempt_unix.store(attempt_s, .release);

        var arena = std.heap.ArenaAllocator.init(self.gpa);
        defer arena.deinit();
        const a = arena.allocator();

        self.mutex.lockUncancelable(self.io);
        const cached_uri = if (self.resolved_jwks_uri) |u| try a.dupe(u8, u) else null;
        self.mutex.unlock(self.io);

        var jwks_url_opt = cached_uri;
        if (jwks_url_opt == null) {
            if (self.cfg.issuer) |iss| {
                const disc_url = try std.fmt.allocPrint(a, "{s}/.well-known/openid-configuration", .{std.mem.trimEnd(u8, iss, "/")});
                if (fetchBoundedBody(a, http_client, disc_url)) |disc_body| {
                    const parsed = try std.json.parseFromSlice(std.json.Value, a, disc_body, .{});
                    if (parsed.value == .object) {
                        if (getStr(parsed.value.object, "jwks_uri")) |u| {
                            const duped_a = try a.dupe(u8, u);
                            const duped_gpa = try self.gpa.dupe(u8, u);
                            self.mutex.lockUncancelable(self.io);
                            if (self.owns_resolved_jwks_uri) {
                                if (self.resolved_jwks_uri) |old_u| self.gpa.free(old_u);
                            }
                            self.resolved_jwks_uri = duped_gpa;
                            self.owns_resolved_jwks_uri = true;
                            self.mutex.unlock(self.io);
                            jwks_url_opt = duped_a;
                        }
                    }
                } else |err| switch (err) {
                    error.ResponseTooLarge => return error.ResponseTooLarge,
                    else => {},
                }
            }
        }
        const jwks_url = jwks_url_opt orelse return error.NoJwksUri;
        const jwks_body = try fetchBoundedBody(a, http_client, jwks_url);
        return self.loadJwksJson(jwks_body);
    }

    pub fn refreshJwks(self: *OidcVerifier, http_client: *std.http.Client) !usize {
        self.refresh_mutex.lockUncancelable(self.io);
        defer self.refresh_mutex.unlock(self.io);
        return self.refreshJwksLocked(http_client);
    }

    fn tryRefreshWithCooldown(self: *OidcVerifier, http_client: *std.http.Client, now_unix: i64, cooldown_secs: i64) void {
        if (now_unix -| self.last_attempt_unix.load(.acquire) < cooldown_secs) return;
        self.refresh_mutex.lockUncancelable(self.io);
        defer self.refresh_mutex.unlock(self.io);
        if (now_unix -| self.last_attempt_unix.load(.monotonic) < cooldown_secs) return;
        _ = self.refreshJwksLocked(http_client) catch {};
    }

    pub fn verifyWithKey(self: *const OidcVerifier, arena: Allocator, token: []const u8, key: JwkKey, now_unix: i64) !VerifiedToken {
        var it = std.mem.splitScalar(u8, token, '.');
        const hdr_b64 = it.next() orelse return error.InvalidToken;
        const pay_b64 = it.next() orelse return error.InvalidToken;
        const sig_b64 = it.next() orelse return error.InvalidToken;
        if (it.next() != null) return error.InvalidToken;
        if (hdr_b64.len == 0 or pay_b64.len == 0 or sig_b64.len == 0) return error.InvalidToken;

        const hdr_bytes = try decodeB64UrlAlloc(arena, hdr_b64);
        const hdr_parsed = try std.json.parseFromSlice(std.json.Value, arena, hdr_bytes, .{});
        if (hdr_parsed.value != .object) return error.InvalidHeader;
        const alg_str = getStr(hdr_parsed.value.object, "alg") orelse return error.InvalidAlg;
        const alg = JwtAlg.parse(alg_str) orelse return error.UnsupportedAlg;

        var alg_allowed = false;
        for (self.cfg.allowedAlgorithms()) |a| if (a == alg) {
            alg_allowed = true;
            break;
        };
        if (!alg_allowed) return error.DisallowedAlg;

        if (key.alg) |jwk_alg| {
            if (jwk_alg != alg) return error.DisallowedAlg;
        }

        const sig_bytes = try decodeB64UrlAlloc(arena, sig_b64);
        const signing_input = token[0 .. hdr_b64.len + 1 + pay_b64.len];
        if (!key.verify(alg, signing_input, sig_bytes)) return error.InvalidSignature;

        const pay_bytes = try decodeB64UrlAlloc(arena, pay_b64);
        const pay_parsed = try std.json.parseFromSlice(std.json.Value, arena, pay_bytes, .{});
        if (pay_parsed.value != .object) return error.InvalidClaims;
        const claims = pay_parsed.value;

        // exp (required, RFC 7519 NumericDate: integer or float, checked in i128 to prevent overflow)
        const exp_val = claims.object.get("exp") orelse return error.MissingExp;
        const exp = parseNumericDate(exp_val) orelse return error.InvalidExp;
        if (@as(i128, now_unix) - @as(i128, self.cfg.leeway_secs) > exp) return error.Expired;

        // nbf (optional, RFC 7519 NumericDate: integer or float; malformed nbf rejected!)
        if (claims.object.get("nbf")) |nbf_val| {
            const nbf = parseNumericDate(nbf_val) orelse return error.InvalidNbf;
            if (@as(i128, now_unix) + @as(i128, self.cfg.leeway_secs) < nbf) return error.NotYetValid;
        }

        // iss (optional)
        if (self.cfg.issuer) |want_iss| {
            const got_iss = getStr(claims.object, "iss") orelse return error.InvalidIssuer;
            if (!std.mem.eql(u8, got_iss, want_iss)) return error.InvalidIssuer;
        }

        // aud (optional)
        if (self.cfg.audience) |want_aud| {
            const aud_val = claims.object.get("aud") orelse return error.InvalidAudience;
            var aud_ok = false;
            switch (aud_val) {
                .string => |s| aud_ok = std.mem.eql(u8, s, want_aud),
                .array => |arr| {
                    for (arr.items) |v| {
                        if (v == .string and std.mem.eql(u8, v.string, want_aud)) {
                            aud_ok = true;
                            break;
                        }
                    }
                },
                else => {},
            }
            if (!aud_ok) return error.InvalidAudience;
        }

        const actor_val = extractJsonPath(claims, self.cfg.actor_claim) orelse return error.MissingActor;
        const actor = switch (actor_val) {
            .string => |s| s,
            else => return error.InvalidActor,
        };

        var groups: std.ArrayList([]const u8) = .empty;
        if (extractJsonPath(claims, self.cfg.groups_claim)) |gv| {
            if (gv == .array) {
                for (gv.array.items) |item| {
                    if (item == .string) try groups.append(arena, item.string);
                }
            }
        }
        return .{ .actor = actor, .group_names = groups.items };
    }

    fn lookupKeyCloned(self: *OidcVerifier, arena: Allocator, kid: []const u8) Allocator.Error!?JwkKey {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        if (self.keys.get(kid)) |k| {
            return try k.clone(arena);
        }
        if (kid.len == 0 and self.keys.count() == 1) {
            var it = self.keys.valueIterator();
            if (it.next()) |only| {
                return try only.clone(arena);
            }
        }
        return null;
    }

    pub fn verifyBearer(self: *OidcVerifier, arena: Allocator, http_client: *std.http.Client, token: []const u8) !VerifiedToken {
        var it = std.mem.splitScalar(u8, token, '.');
        const hdr_b64 = it.next() orelse return error.InvalidToken;
        if (it.next() == null or it.next() == null or it.next() != null) return error.InvalidToken;
        const hdr_bytes = try decodeB64UrlAlloc(arena, hdr_b64);
        const hdr_parsed = try std.json.parseFromSlice(std.json.Value, arena, hdr_bytes, .{});
        if (hdr_parsed.value != .object) return error.InvalidHeader;
        const kid = getStr(hdr_parsed.value.object, "kid") orelse "";

        const now_unix: i64 = @intCast(@divFloor(Io.Clock.Timestamp.now(self.io, .real).raw.nanoseconds, std.time.ns_per_s));
        const last_ok = self.last_refresh_unix.load(.acquire);
        if (last_ok > 0 and self.cfg.refresh_secs > 0 and (now_unix -| last_ok >= self.cfg.refresh_secs)) {
            self.tryRefreshWithCooldown(http_client, now_unix, JWKS_REFRESH_FAILURE_COOLDOWN_SECS);
        }

        var maybe_key = try self.lookupKeyCloned(arena, kid);

        if (maybe_key == null) {
            self.tryRefreshWithCooldown(http_client, now_unix, JWKS_REFRESH_FAILURE_COOLDOWN_SECS);
            maybe_key = try self.lookupKeyCloned(arena, kid);
        }
        const key = maybe_key orelse return error.UnknownKey;
        return self.verifyWithKey(arena, token, key, now_unix);
    }
};

fn parseNumericDate(v: std.json.Value) ?i128 {
    return switch (v) {
        .integer => |n| @as(i128, n),
        .float => |f| blk: {
            if (!std.math.isFinite(f)) break :blk null;
            if (f < -9.0e18 or f > 9.0e18) break :blk null;
            break :blk @as(i128, @intFromFloat(@floor(f)));
        },
        .number_string => |s| blk: {
            if (std.fmt.parseInt(i128, s, 10)) |i| break :blk i else |_| {}
            const f = std.fmt.parseFloat(f64, s) catch break :blk null;
            if (!std.math.isFinite(f) or f < -9.0e18 or f > 9.0e18) break :blk null;
            break :blk @as(i128, @intFromFloat(@floor(f)));
        },
        else => null,
    };
}

fn getStr(obj: std.json.ObjectMap, key: []const u8) ?[]const u8 {
    const v = obj.get(key) orelse return null;
    return switch (v) {
        .string => |s| s,
        else => null,
    };
}

fn extractJsonPath(root: std.json.Value, path: []const u8) ?std.json.Value {
    var cur = root;
    var it = std.mem.splitScalar(u8, path, '.');
    while (it.next()) |seg| {
        if (cur != .object) return null;
        cur = cur.object.get(seg) orelse return null;
    }
    return cur;
}

/// Strict RFC 7515 §2 base64url decoder: rejects `=` padding, non-base64url chars,
/// and non-canonical trailing pad bits.
fn decodeB64UrlAlloc(alloc: Allocator, input: []const u8) ![]u8 {
    if (std.mem.indexOfScalar(u8, input, '=') != null) return error.InvalidPadding;
    if (input.len % 4 == 1) return error.InvalidBase64Length;
    const len = try std.base64.url_safe_no_pad.Decoder.calcSizeForSlice(input);
    const out = try alloc.alloc(u8, len);
    errdefer alloc.free(out);
    try std.base64.url_safe_no_pad.Decoder.decode(out, input);
    // Verify canonical encoding (reject non-zero unused trailing bits)
    if (input.len > 0) {
        const reencoded_len = std.base64.url_safe_no_pad.Encoder.calcSize(out.len);
        if (reencoded_len != input.len) return error.NonCanonicalBase64;
        var tail_in: [4]u8 = undefined;
        const rem = out.len % 3;
        const tail_bytes = if (rem == 0) @as(usize, 3) else rem;
        const enc_tail = std.base64.url_safe_no_pad.Encoder.encode(&tail_in, out[out.len - tail_bytes ..]);
        if (enc_tail[enc_tail.len - 1] != input[input.len - 1]) return error.NonCanonicalBase64;
    }
    return out;
}

fn decodeB64UrlStack(comptime N: usize, input: []const u8) ?[N]u8 {
    if (std.mem.indexOfScalar(u8, input, '=') != null) return null;
    if (input.len % 4 == 1) return null;
    const len = std.base64.url_safe_no_pad.Decoder.calcSizeForSlice(input) catch return null;
    if (len != N) return null;
    var out: [N]u8 = undefined;
    std.base64.url_safe_no_pad.Decoder.decode(&out, input) catch return null;
    if (input.len > 0) {
        var reenc: [std.base64.url_safe_no_pad.Encoder.calcSize(N)]u8 = undefined;
        const s = std.base64.url_safe_no_pad.Encoder.encode(&reenc, &out);
        if (!std.mem.eql(u8, s, input)) return null;
    }
    return out;
}

fn b64UrlEncodeAlloc(alloc: Allocator, bytes: []const u8) ![]u8 {
    const out = try alloc.alloc(u8, std.base64.url_safe_no_pad.Encoder.calcSize(bytes.len));
    _ = std.base64.url_safe_no_pad.Encoder.encode(out, bytes);
    return out;
}

test "pure-zig EdDSA, ES256, HS256, RS256, and PS256 JWT verification" {
    const gpa = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var threaded: Io.Threaded = .init(gpa, .{});
    defer threaded.deinit();

    const verifier = OidcVerifier.init(gpa, threaded.io(), .{
        .enabled = true,
        .issuer = "https://idp.test",
        .audience = "api",
        .algorithms = &.{ .EdDSA, .ES256, .HS256, .RS256, .PS256 },
    });

    const pay_json = "{\"sub\":\"alice\",\"iss\":\"https://idp.test\",\"aud\":\"api\",\"exp\":9223372036854775807,\"nbf\":1899999900.5,\"groups\":[\"Admin\"]}";
    const pay_b64 = try b64UrlEncodeAlloc(a, pay_json);

    // 1. EdDSA (Ed25519)
    {
        const seed: [32]u8 = @splat(0x42);
        const kp = try std.crypto.sign.Ed25519.KeyPair.generateDeterministic(seed);
        const jwk: JwkKey = .{ .material = .{ .ed25519 = kp.public_key.toBytes() } };
        const hdr_b64 = try b64UrlEncodeAlloc(a, "{\"alg\":\"EdDSA\",\"kid\":\"ed1\"}");
        const signing_input = try std.fmt.allocPrint(a, "{s}.{s}", .{ hdr_b64, pay_b64 });
        const sig = try kp.sign(signing_input, null);
        const sig_b64 = try b64UrlEncodeAlloc(a, &sig.toBytes());
        const token = try std.fmt.allocPrint(a, "{s}.{s}", .{ signing_input, sig_b64 });

        const vt = try verifier.verifyWithKey(a, token, jwk, 1900000000);
        try std.testing.expectEqualStrings("alice", vt.actor);
        try std.testing.expectEqual(@as(usize, 1), vt.group_names.len);
        try std.testing.expectEqualStrings("Admin", vt.group_names[0]);

        // Reject padding '=' in JWT segment
        const padded = try std.fmt.allocPrint(a, "{s}=", .{token});
        try std.testing.expectError(error.InvalidPadding, verifier.verifyWithKey(a, padded, jwk, 1900000000));

        // Tampered signature must fail
        const bad = try a.dupe(u8, token);
        bad[bad.len - 2] = if (bad[bad.len - 2] == 'A') 'B' else 'A';
        try std.testing.expectError(error.InvalidSignature, verifier.verifyWithKey(a, bad, jwk, 1900000000));
    }

    // 2. ES256 (ECDSA P-256)
    {
        const Ecdsa = std.crypto.sign.ecdsa.EcdsaP256Sha256;
        const seed: [32]u8 = @splat(0x27);
        const kp = try Ecdsa.KeyPair.generateDeterministic(seed);
        const jwk: JwkKey = .{ .material = .{ .ec_p256 = kp.public_key.toUncompressedSec1() } };
        const hdr_b64 = try b64UrlEncodeAlloc(a, "{\"alg\":\"ES256\",\"kid\":\"ec1\"}");
        const signing_input = try std.fmt.allocPrint(a, "{s}.{s}", .{ hdr_b64, pay_b64 });
        const sig = try kp.sign(signing_input, null);
        const sig_b64 = try b64UrlEncodeAlloc(a, &sig.toBytes());
        const token = try std.fmt.allocPrint(a, "{s}.{s}", .{ signing_input, sig_b64 });

        const vt = try verifier.verifyWithKey(a, token, jwk, 1900000000);
        try std.testing.expectEqualStrings("alice", vt.actor);
    }

    // 3. HS256 (HMAC-SHA256)
    {
        const secret = "super-secret-symmetric-key-32byt";
        const jwk: JwkKey = .{ .material = .{ .oct = secret } };
        const hdr_b64 = try b64UrlEncodeAlloc(a, "{\"alg\":\"HS256\",\"kid\":\"hs1\"}");
        const signing_input = try std.fmt.allocPrint(a, "{s}.{s}", .{ hdr_b64, pay_b64 });
        var mac: [32]u8 = undefined;
        std.crypto.auth.hmac.sha2.HmacSha256.create(&mac, signing_input, secret);
        const sig_b64 = try b64UrlEncodeAlloc(a, &mac);
        const token = try std.fmt.allocPrint(a, "{s}.{s}", .{ signing_input, sig_b64 });

        const vt = try verifier.verifyWithKey(a, token, jwk, 1900000000);
        try std.testing.expectEqualStrings("alice", vt.actor);
    }

    // 4. RS256 & PS256 (2048-bit RSA with deterministic test key p * q, e = 65537)
    // p and q are 1024-bit primes so n = p * q is 2048 bits (256 bytes, MSB >= 0x80).
    {
        // RFC 7515 Appendix A.2 2048-bit RSA test key (e = 65537)
        const Modulus = std.crypto.ff.Modulus(2048);
        const rfc_n_b64 =
            "ofgWCuLjybRlzo0tZWJjNiuSfb4p4fAkd_wWJcyQoTbji9k0l8W26mPddxHmfHQp-Vaw-4qPCJrcS2mJPMEzP1Pt0Bm4d4QlL-yRT-SFd2lZS-pCgNMsD1W_YpRPEwOWvG6b32690r2jZ47soMZo9wGzjb_7OMg0LOL-bSf63kpaSHSXndS5z5rexMdbBYUsLA9e-KXBdQOS-UTo7WTBEMa2R2CapHg665xsmtdVMTBQY4uDZlxvb3qCo5ZwKh9kG4LT6_I5IhlJH7aGhyxXFvUK-DWNmoudF8NAco9_h9iaGNj8q2ethFkMLs91kzk2PAcDTW9gb54h4FRWyuXpoQ";
        const rfc_e_b64 = "AQAB";
        const rfc_d_b64 =
            "Eq5xpGnNCivDflJsRQBXHx1hdR1k6Ulwe2JZD50LpXyWPEAeP88vLNO97IjlA7_GQ5sLKMgvfTeXZx9SE-7YwVol2NXOoAJe46sui395IW_GO-pWJ1O0BkTGoVEn2bKVRUCgu-GjBVaYLU6f3l9kJfFNS3E0QbVdxzubSu3Mkqzjkn439X0M_V51gfpRLI9JYanrC4D4qAdGcopV_0ZHHzQlBjudU2QvXt4ehNYTCBr6XCLQUShb1juUO1ZdiYoFaFQT5Tw8bGUl_x_jTj3ccPDVZFD9pIuhLhBOneufuBiB4cS98l2SR_RQyGWSeWjnczT0QU91p1DhOVRuOopznQ";

        const n_bytes = try decodeB64UrlAlloc(a, rfc_n_b64);
        const e_bytes = try decodeB64UrlAlloc(a, rfc_e_b64);
        const d_bytes = try decodeB64UrlAlloc(a, rfc_d_b64);
        try std.testing.expectEqual(@as(usize, 256), n_bytes.len);

        const mod_n = try Modulus.fromBytes(n_bytes, .big);
        const d_fe = try Modulus.Fe.fromBytes(mod_n, d_bytes, .big);
        const rsa_jwk: JwkKey = .{ .material = .{ .rsa = .{ .n = n_bytes, .e = e_bytes } } };

        // Sign RS256 (EMSA-PKCS1-v1_5 SHA-256)
        {
            const hdr_b64 = try b64UrlEncodeAlloc(a, "{\"alg\":\"RS256\",\"kid\":\"rsa1\"}");
            const signing_input = try std.fmt.allocPrint(a, "{s}.{s}", .{ hdr_b64, pay_b64 });
            var digest: [32]u8 = undefined;
            std.crypto.hash.sha2.Sha256.hash(signing_input, &digest, .{});
            const sha256_der = [_]u8{
                0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86,
                0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05,
                0x00, 0x04, 0x20,
            };
            var em: [256]u8 = undefined;
            em[0] = 0x00;
            em[1] = 0x01;
            const ps_end = 256 - 32 - sha256_der.len - 1;
            @memset(em[2..ps_end], 0xff);
            em[ps_end] = 0x00;
            @memcpy(em[ps_end + 1 ..][0..sha256_der.len], &sha256_der);
            @memcpy(em[256 - 32 ..], &digest);

            const m_fe = try Modulus.Fe.fromBytes(mod_n, &em, .big);
            const sig_fe = try mod_n.pow(m_fe, d_fe);
            var sig_bytes: [256]u8 = undefined;
            try sig_fe.toBytes(&sig_bytes, .big);

            const sig_b64 = try b64UrlEncodeAlloc(a, &sig_bytes);
            const token = try std.fmt.allocPrint(a, "{s}.{s}", .{ signing_input, sig_b64 });
            const vt = try verifier.verifyWithKey(a, token, rsa_jwk, 1900000000);
            try std.testing.expectEqualStrings("alice", vt.actor);

            // Wrong-length (384-byte / 512-byte) signature on 2048-bit key MUST fail cleanly (no panic!)
            var wrong_384: [384]u8 = @splat(0x11);
            try std.testing.expect(!rsa_jwk.verify(.RS256, signing_input, &wrong_384));
            var wrong_512: [512]u8 = @splat(0x22);
            try std.testing.expect(!rsa_jwk.verify(.RS256, signing_input, &wrong_512));
        }

        // Sign PS256 (EMSA-PSS SHA-256, sLen = 32)
        {
            const hdr_b64 = try b64UrlEncodeAlloc(a, "{\"alg\":\"PS256\",\"kid\":\"rsa1\"}");
            const signing_input = try std.fmt.allocPrint(a, "{s}.{s}", .{ hdr_b64, pay_b64 });
            var m_hash: [32]u8 = undefined;
            std.crypto.hash.sha2.Sha256.hash(signing_input, &m_hash, .{});
            const salt: [32]u8 = @splat(0x5a);
            var m_prime: [8 + 32 + 32]u8 = @splat(0);
            @memcpy(m_prime[8..40], &m_hash);
            @memcpy(m_prime[40..72], &salt);
            var h: [32]u8 = undefined;
            std.crypto.hash.sha2.Sha256.hash(&m_prime, &h, .{});

            const db_len = 256 - 32 - 1; // 223
            var db: [db_len]u8 = @splat(0);
            db[db_len - 32 - 1] = 0x01;
            @memcpy(db[db_len - 32 ..], &salt);

            // MGF1-SHA256
            var mask: [256]u8 = undefined;
            var counter: u32 = 0;
            var idx: usize = 0;
            while (idx < db_len) : (counter += 1) {
                var seed_ctr: [36]u8 = undefined;
                @memcpy(seed_ctr[0..32], &h);
                std.mem.writeInt(u32, seed_ctr[32..36], counter, .big);
                std.crypto.hash.sha2.Sha256.hash(&seed_ctr, mask[idx..][0..32], .{});
                idx += 32;
            }
            var em: [256]u8 = undefined;
            for (0..db_len) |i| em[i] = db[i] ^ mask[i];
            em[0] &= 0x7f; // clear top bit (8*256 - 2047 = 1 bit)
            @memcpy(em[db_len .. db_len + 32], &h);
            em[255] = 0xbc;

            const m_fe = try Modulus.Fe.fromBytes(mod_n, &em, .big);
            const sig_fe = try mod_n.pow(m_fe, d_fe);
            var sig_bytes: [256]u8 = undefined;
            try sig_fe.toBytes(&sig_bytes, .big);

            const sig_b64 = try b64UrlEncodeAlloc(a, &sig_bytes);
            const token = try std.fmt.allocPrint(a, "{s}.{s}", .{ signing_input, sig_b64 });
            const vt = try verifier.verifyWithKey(a, token, rsa_jwk, 1900000000);
            try std.testing.expectEqualStrings("alice", vt.actor);

            // Wrong-length (384-byte / 512-byte) signature on PS256 MUST fail cleanly without tripping assert(emLen == em.len)!
            var wrong_384: [384]u8 = @splat(0x01);
            try std.testing.expect(!rsa_jwk.verify(.PS256, signing_input, &wrong_384));
            var wrong_512: [512]u8 = @splat(0x01);
            try std.testing.expect(!rsa_jwk.verify(.PS256, signing_input, &wrong_512));
        }
    }
}

test "JWKS rotation eviction, use/alg checks, kid-less JWKS, and malformed nbf rejection" {
    const gpa = std.testing.allocator;
    var threaded: Io.Threaded = .init(gpa, .{});
    defer threaded.deinit();

    var verifier = OidcVerifier.init(gpa, threaded.io(), .{
        .enabled = true,
        .algorithms = &.{ .HS256, .EdDSA },
    });
    defer verifier.deinit();

    // Load JWKS with:
    //  - encryption key ("use": "enc") -> must be rejected
    //  - signing key without "kid" and restricted to "alg": "HS256"
    const secret = "0123456789abcdef0123456789abcdef";
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const k_b64 = try b64UrlEncodeAlloc(a, secret);

    const jwks_1 = try std.fmt.allocPrint(
        a,
        "{{\"keys\":[{{\"kty\":\"oct\",\"use\":\"enc\",\"kid\":\"enc1\",\"k\":\"{s}\"}},{{\"kty\":\"oct\",\"use\":\"sig\",\"alg\":\"HS256\",\"k\":\"{s}\"}}]}}",
        .{ k_b64, k_b64 },
    );
    const loaded_1 = try verifier.loadJwksJson(jwks_1);
    try std.testing.expectEqual(@as(usize, 1), loaded_1);

    // Kid-less JWT matches single kid-less JWK
    const hdr_b64 = try b64UrlEncodeAlloc(a, "{\"alg\":\"HS256\"}");
    const pay_b64 = try b64UrlEncodeAlloc(a, "{\"sub\":\"bob\",\"exp\":2000000000}");
    const signing_input = try std.fmt.allocPrint(a, "{s}.{s}", .{ hdr_b64, pay_b64 });
    var mac: [32]u8 = undefined;
    std.crypto.auth.hmac.sha2.HmacSha256.create(&mac, signing_input, secret);
    const sig_b64 = try b64UrlEncodeAlloc(a, &mac);
    const token = try std.fmt.allocPrint(a, "{s}.{s}", .{ signing_input, sig_b64 });

    const matched_key = (try verifier.lookupKeyCloned(a, "")).?;
    const vt = try verifier.verifyWithKey(a, token, matched_key, 1900000000);
    try std.testing.expectEqualStrings("bob", vt.actor);

    // JWK alg mismatch must be rejected
    const wrong_alg_jwk: JwkKey = .{ .material = .{ .oct = secret }, .alg = .EdDSA };
    try std.testing.expectError(error.DisallowedAlg, verifier.verifyWithKey(a, token, wrong_alg_jwk, 1900000000));

    // Malformed nbf (string/boolean) must return error.InvalidNbf
    const bad_nbf_pay = try b64UrlEncodeAlloc(a, "{\"sub\":\"bob\",\"exp\":2000000000,\"nbf\":\"not-a-number\"}");
    const bad_nbf_in = try std.fmt.allocPrint(a, "{s}.{s}", .{ hdr_b64, bad_nbf_pay });
    std.crypto.auth.hmac.sha2.HmacSha256.create(&mac, bad_nbf_in, secret);
    const bad_nbf_sig = try b64UrlEncodeAlloc(a, &mac);
    const bad_nbf_tok = try std.fmt.allocPrint(a, "{s}.{s}", .{ bad_nbf_in, bad_nbf_sig });
    try std.testing.expectError(error.InvalidNbf, verifier.verifyWithKey(a, bad_nbf_tok, matched_key, 1900000000));

    // Rotate JWKS to an empty set -> old key MUST be evicted and freed with zero leaks!
    const loaded_2 = try verifier.loadJwksJson("{\"keys\":[]}");
    try std.testing.expectEqual(@as(usize, 0), loaded_2);
    try std.testing.expectEqual(@as(?JwkKey, null), try verifier.lookupKeyCloned(a, ""));

    // Failed JWKS refresh still records `last_attempt_unix` so repeated unknown-kid lookups honor cooldown.
    verifier.last_attempt_unix.store(0, .release);
    var client: std.http.Client = .{ .allocator = gpa, .io = threaded.io() };
    defer client.deinit();
    try std.testing.expectError(error.NoJwksUri, verifier.refreshJwks(&client));
    try std.testing.expect(verifier.last_attempt_unix.load(.acquire) > 0);
}

test "OidcConfig.fromEnv parses OIDC_ALGORITHMS and OIDC_REFRESH_SECS safely by value" {
    const gpa = std.testing.allocator;
    var env = std.process.Environ.Map.init(gpa);
    defer env.deinit();
    try env.put("OIDC_ISSUER", "https://auth.example.test");
    try env.put("OIDC_ALGORITHMS", "RS256, PS256, ES256, EdDSA, RS256");
    try env.put("OIDC_REFRESH_SECS", "120");

    const cfg = OidcConfig.fromEnv(&env);
    try std.testing.expect(cfg.enabled);
    try std.testing.expectEqual(@as(i64, 120), cfg.refresh_secs);
    const algs = cfg.allowedAlgorithms();
    try std.testing.expectEqual(@as(usize, 4), algs.len);
    try std.testing.expectEqual(JwtAlg.RS256, algs[0]);
    try std.testing.expectEqual(JwtAlg.PS256, algs[1]);
    try std.testing.expectEqual(JwtAlg.ES256, algs[2]);
    try std.testing.expectEqual(JwtAlg.EdDSA, algs[3]);
}
