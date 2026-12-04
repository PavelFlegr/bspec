//! Pure-Zig OIDC / JWT + JWKS verifier using `std.crypto` and `std.http.Client`.
//! Zero external dependencies — supports EdDSA (Ed25519), ES256 (P-256), ES384 (P-384),
//! HS256, OIDC discovery, JWKS caching + rotation, exp/nbf/iss/aud checks, and dot-path claims.

const std = @import("std");
const Io = std.Io;
const Allocator = std.mem.Allocator;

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

pub const JwkKey = union(enum) {
    rsa: struct { n: []const u8, e: []const u8 },
    ed25519: [32]u8,
    ec_p256: [65]u8, // uncompressed SEC1: 0x04 || x(32) || y(32)
    ec_p384: [97]u8, // uncompressed SEC1: 0x04 || x(48) || y(48)
    oct: []const u8,

    pub fn fromJson(gpa: Allocator, obj: std.json.ObjectMap) ?JwkKey {
        const kty = getStr(obj, "kty") orelse return null;
        if (std.mem.eql(u8, kty, "RSA")) {
            const n = decodeB64UrlAlloc(gpa, getStr(obj, "n") orelse return null) catch return null;
            const e = decodeB64UrlAlloc(gpa, getStr(obj, "e") orelse return null) catch return null;
            return .{ .rsa = .{ .n = n, .e = e } };
        } else if (std.mem.eql(u8, kty, "OKP")) {
            const crv = getStr(obj, "crv") orelse return null;
            if (!std.mem.eql(u8, crv, "Ed25519")) return null;
            const xb = decodeB64UrlStack(32, getStr(obj, "x") orelse return null) orelse return null;
            return .{ .ed25519 = xb };
        } else if (std.mem.eql(u8, kty, "EC")) {
            const crv = getStr(obj, "crv") orelse return null;
            if (std.mem.eql(u8, crv, "P-256")) {
                const x = decodeB64UrlStack(32, getStr(obj, "x") orelse return null) orelse return null;
                const y = decodeB64UrlStack(32, getStr(obj, "y") orelse return null) orelse return null;
                var sec1: [65]u8 = undefined;
                sec1[0] = 0x04;
                @memcpy(sec1[1..33], &x);
                @memcpy(sec1[33..65], &y);
                return .{ .ec_p256 = sec1 };
            } else if (std.mem.eql(u8, crv, "P-384")) {
                const x = decodeB64UrlStack(48, getStr(obj, "x") orelse return null) orelse return null;
                const y = decodeB64UrlStack(48, getStr(obj, "y") orelse return null) orelse return null;
                var sec1: [97]u8 = undefined;
                sec1[0] = 0x04;
                @memcpy(sec1[1..49], &x);
                @memcpy(sec1[49..97], &y);
                return .{ .ec_p384 = sec1 };
            }
        } else if (std.mem.eql(u8, kty, "oct")) {
            const k = getStr(obj, "k") orelse return null;
            const dec = decodeB64UrlAlloc(gpa, k) catch return null;
            return .{ .oct = dec };
        }
        return null;
    }

    pub fn verify(self: JwkKey, alg: JwtAlg, msg: []const u8, sig: []const u8) bool {
        switch (alg) {
            .RS256, .RS384, .RS512, .PS256, .PS384, .PS512 => switch (self) {
                .rsa => |r| {
                    const rsa = std.crypto.Certificate.rsa;
                    const pk = rsa.PublicKey.fromBytes(r.e, r.n) catch return false;
                    return switch (sig.len) {
                        256 => verifyRsaSized(256, alg, sig[0..256], msg, pk),
                        384 => verifyRsaSized(384, alg, sig[0..384], msg, pk),
                        512 => verifyRsaSized(512, alg, sig[0..512], msg, pk),
                        else => false,
                    };
                },
                else => return false,
            },
            .EdDSA => switch (self) {
                .ed25519 => |pk_bytes| {
                    if (sig.len != 64) return false;
                    const pk = std.crypto.sign.Ed25519.PublicKey.fromBytes(pk_bytes) catch return false;
                    const s = std.crypto.sign.Ed25519.Signature.fromBytes(sig[0..64].*);
                    s.verify(msg, pk) catch return false;
                    return true;
                },
                else => return false,
            },
            .ES256 => switch (self) {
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
            .ES384 => switch (self) {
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
            .HS256 => switch (self) {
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

fn verifyRsaSized(comptime N: usize, alg: JwtAlg, sig: *const [N]u8, msg: []const u8, pk: std.crypto.Certificate.rsa.PublicKey) bool {
    const rsa = std.crypto.Certificate.rsa;
    const sha2 = std.crypto.hash.sha2;
    const res = switch (alg) {
        .RS256 => rsa.PKCS1v1_5Signature.verify(N, sig, msg, pk, sha2.Sha256),
        .RS384 => rsa.PKCS1v1_5Signature.verify(N, sig, msg, pk, sha2.Sha384),
        .RS512 => rsa.PKCS1v1_5Signature.verify(N, sig, msg, pk, sha2.Sha512),
        .PS256 => rsa.PSSSignature.verify(N, sig, msg, pk, sha2.Sha256),
        .PS384 => rsa.PSSSignature.verify(N, sig, msg, pk, sha2.Sha384),
        .PS512 => rsa.PSSSignature.verify(N, sig, msg, pk, sha2.Sha512),
        else => return false,
    };
    return if (res) |_| true else |_| false;
}

pub const OidcConfig = struct {
    enabled: bool = false,
    issuer: ?[]const u8 = null,
    jwks_uri: ?[]const u8 = null,
    audience: ?[]const u8 = null,
    algorithms: []const JwtAlg = &.{ .RS256, .ES256, .EdDSA },
    actor_claim: []const u8 = "sub",
    groups_claim: []const u8 = "groups",
    leeway_secs: i64 = 30,
    refresh_secs: i64 = 300,
    dev_allow_x_actor: bool = true,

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
        if (env.get("OIDC_ACTOR_CLAIM")) |v| if (v.len > 0) {
            cfg.actor_claim = v;
        };
        if (env.get("OIDC_GROUPS_CLAIM")) |v| if (v.len > 0) {
            cfg.groups_claim = v;
        };
        if (env.get("OIDC_LEEWAY_SECS")) |v| {
            cfg.leeway_secs = std.fmt.parseInt(i64, v, 10) catch 30;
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

pub const OidcVerifier = struct {
    gpa: Allocator,
    io: Io,
    cfg: OidcConfig,
    mutex: Io.Mutex = .init,
    keys: std.StringHashMapUnmanaged(JwkKey) = .empty,
    resolved_jwks_uri: ?[]const u8 = null,
    last_refresh_unix: std.atomic.Value(i64) = .init(0),

    pub fn init(gpa: Allocator, io: Io, cfg: OidcConfig) OidcVerifier {
        return .{
            .gpa = gpa,
            .io = io,
            .cfg = cfg,
            .resolved_jwks_uri = cfg.jwks_uri,
        };
    }

    pub fn refreshJwks(self: *OidcVerifier, http_client: *std.http.Client) !usize {
        var arena = std.heap.ArenaAllocator.init(self.gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var uri = self.resolved_jwks_uri;
        if (uri == null) {
            if (self.cfg.issuer) |iss| {
                const disc_url = try std.fmt.allocPrint(a, "{s}/.well-known/openid-configuration", .{std.mem.trimEnd(u8, iss, "/")});
                var body_w: Io.Writer.Allocating = .init(a);
                const res = try http_client.fetch(.{
                    .location = .{ .url = disc_url },
                    .response_writer = &body_w.writer,
                });
                if (res.status == .ok) {
                    const parsed = try std.json.parseFromSlice(std.json.Value, a, body_w.written(), .{});
                    if (parsed.value == .object) {
                        if (getStr(parsed.value.object, "jwks_uri")) |u| {
                            uri = try self.gpa.dupe(u8, u);
                            self.resolved_jwks_uri = uri;
                        }
                    }
                }
            }
        }
        const jwks_url = uri orelse return error.NoJwksUri;
        var body_w: Io.Writer.Allocating = .init(a);
        const res = try http_client.fetch(.{
            .location = .{ .url = jwks_url },
            .response_writer = &body_w.writer,
        });
        if (res.status != .ok) return error.JwksFetchFailed;
        const parsed = try std.json.parseFromSlice(std.json.Value, a, body_w.written(), .{});
        if (parsed.value != .object) return error.InvalidJwks;
        const keys_val = parsed.value.object.get("keys") orelse return error.InvalidJwks;
        if (keys_val != .array) return error.InvalidJwks;

        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        var count: usize = 0;
        for (keys_val.array.items) |item| {
            if (item != .object) continue;
            const kid = getStr(item.object, "kid") orelse continue;
            const key = JwkKey.fromJson(self.gpa, item.object) orelse continue;
            const kid_copy = try self.gpa.dupe(u8, kid);
            try self.keys.put(self.gpa, kid_copy, key);
            count += 1;
        }
        const now_s = @divFloor(Io.Clock.Timestamp.now(self.io, .real).raw.nanoseconds, std.time.ns_per_s);
        self.last_refresh_unix.store(@intCast(now_s), .monotonic);
        return count;
    }

    pub fn verifyWithKey(self: *const OidcVerifier, arena: Allocator, token: []const u8, key: JwkKey, now_unix: i64) !VerifiedToken {
        var it = std.mem.splitScalar(u8, token, '.');
        const hdr_b64 = it.next() orelse return error.InvalidToken;
        const pay_b64 = it.next() orelse return error.InvalidToken;
        const sig_b64 = it.next() orelse return error.InvalidToken;
        if (it.next() != null) return error.InvalidToken;

        const hdr_bytes = try decodeB64UrlAlloc(arena, hdr_b64);
        const hdr_parsed = try std.json.parseFromSlice(std.json.Value, arena, hdr_bytes, .{});
        if (hdr_parsed.value != .object) return error.InvalidHeader;
        const alg_str = getStr(hdr_parsed.value.object, "alg") orelse return error.InvalidAlg;
        const alg = JwtAlg.parse(alg_str) orelse return error.UnsupportedAlg;

        var alg_allowed = false;
        for (self.cfg.algorithms) |a| if (a == alg) {
            alg_allowed = true;
            break;
        };
        if (!alg_allowed) return error.DisallowedAlg;

        const sig_bytes = try decodeB64UrlAlloc(arena, sig_b64);
        const signing_input = token[0 .. hdr_b64.len + 1 + pay_b64.len];
        if (!key.verify(alg, signing_input, sig_bytes)) return error.InvalidSignature;

        const pay_bytes = try decodeB64UrlAlloc(arena, pay_b64);
        const pay_parsed = try std.json.parseFromSlice(std.json.Value, arena, pay_bytes, .{});
        if (pay_parsed.value != .object) return error.InvalidClaims;
        const claims = pay_parsed.value;

        // exp (required)
        const exp_val = claims.object.get("exp") orelse return error.MissingExp;
        const exp: i64 = switch (exp_val) {
            .integer => |n| n,
            else => return error.InvalidExp,
        };
        if (now_unix > exp + self.cfg.leeway_secs) return error.Expired;

        // nbf (optional)
        if (claims.object.get("nbf")) |nbf_val| {
            if (nbf_val == .integer) {
                if (now_unix + self.cfg.leeway_secs < nbf_val.integer) return error.NotYetValid;
            }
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

    pub fn verifyBearer(self: *OidcVerifier, arena: Allocator, http_client: *std.http.Client, token: []const u8) !VerifiedToken {
        var it = std.mem.splitScalar(u8, token, '.');
        const hdr_b64 = it.next() orelse return error.InvalidToken;
        const hdr_bytes = try decodeB64UrlAlloc(arena, hdr_b64);
        const hdr_parsed = try std.json.parseFromSlice(std.json.Value, arena, hdr_bytes, .{});
        if (hdr_parsed.value != .object) return error.InvalidHeader;
        const kid = getStr(hdr_parsed.value.object, "kid") orelse "";

        const now_unix: i64 = @intCast(@divFloor(Io.Clock.Timestamp.now(self.io, .real).raw.nanoseconds, std.time.ns_per_s));
        self.mutex.lockUncancelable(self.io);
        var maybe_key = self.keys.get(kid);
        self.mutex.unlock(self.io);

        if (maybe_key == null) {
            if (now_unix - self.last_refresh_unix.load(.monotonic) >= 10) {
                _ = self.refreshJwks(http_client) catch {};
                self.mutex.lockUncancelable(self.io);
                maybe_key = self.keys.get(kid);
                self.mutex.unlock(self.io);
            }
        }
        const key = maybe_key orelse return error.UnknownKey;
        return self.verifyWithKey(arena, token, key, now_unix);
    }
};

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

fn decodeB64UrlAlloc(alloc: Allocator, input: []const u8) ![]u8 {
    const trimmed = std.mem.trimEnd(u8, input, "=");
    const len = try std.base64.url_safe_no_pad.Decoder.calcSizeForSlice(trimmed);
    const out = try alloc.alloc(u8, len);
    try std.base64.url_safe_no_pad.Decoder.decode(out, trimmed);
    return out;
}

fn decodeB64UrlStack(comptime N: usize, input: []const u8) ?[N]u8 {
    const trimmed = std.mem.trimEnd(u8, input, "=");
    const len = std.base64.url_safe_no_pad.Decoder.calcSizeForSlice(trimmed) catch return null;
    if (len != N) return null;
    var out: [N]u8 = undefined;
    std.base64.url_safe_no_pad.Decoder.decode(&out, trimmed) catch return null;
    return out;
}

test "pure-zig Ed25519 JWT verification" {
    const gpa = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const seed: [32]u8 = @splat(0x42);
    const kp = try std.crypto.sign.Ed25519.KeyPair.generateDeterministic(seed);
    const jwk: JwkKey = .{ .ed25519 = kp.public_key.toBytes() };

    const hdr_json = "{\"alg\":\"EdDSA\",\"kid\":\"k1\"}";
    const pay_json = "{\"sub\":\"alice\",\"iss\":\"https://idp.test\",\"aud\":\"api\",\"exp\":2000000000,\"groups\":[\"Admin\"]}";

    const hdr_b64 = try a.alloc(u8, std.base64.url_safe_no_pad.Encoder.calcSize(hdr_json.len));
    _ = std.base64.url_safe_no_pad.Encoder.encode(hdr_b64, hdr_json);
    const pay_b64 = try a.alloc(u8, std.base64.url_safe_no_pad.Encoder.calcSize(pay_json.len));
    _ = std.base64.url_safe_no_pad.Encoder.encode(pay_b64, pay_json);

    const signing_input = try std.fmt.allocPrint(a, "{s}.{s}", .{ hdr_b64, pay_b64 });
    const sig = try kp.sign(signing_input, null);
    const sig_bytes = sig.toBytes();
    const sig_b64 = try a.alloc(u8, std.base64.url_safe_no_pad.Encoder.calcSize(sig_bytes.len));
    _ = std.base64.url_safe_no_pad.Encoder.encode(sig_b64, &sig_bytes);
    const token = try std.fmt.allocPrint(a, "{s}.{s}", .{ signing_input, sig_b64 });

    var threaded: Io.Threaded = .init(gpa, .{});
    defer threaded.deinit();
    const verifier = OidcVerifier.init(gpa, threaded.io(), .{
        .enabled = true,
        .issuer = "https://idp.test",
        .audience = "api",
        .algorithms = &.{.EdDSA},
    });

    const verified = try verifier.verifyWithKey(a, token, jwk, 1900000000);
    try std.testing.expectEqualStrings("alice", verified.actor);
    try std.testing.expectEqual(@as(usize, 1), verified.group_names.len);
    try std.testing.expectEqualStrings("Admin", verified.group_names[0]);

    // Expired must fail
    try std.testing.expectError(error.Expired, verifier.verifyWithKey(a, token, jwk, 2000000100));

    // Tampered signature must fail
    const bad = try a.dupe(u8, token);
    bad[bad.len - 1] = if (bad[bad.len - 1] == 'A') 'B' else 'A';
    try std.testing.expectError(error.InvalidSignature, verifier.verifyWithKey(a, bad, jwk, 1900000000));
}
