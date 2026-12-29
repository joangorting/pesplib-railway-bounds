// Clean-Room C++20 Exact PESP Dual-Certificate Verifier.
// Zero LP/MIP solvers, zero floating-point arithmetic in certification,
// strict JSON parser (no duplicate keys, no floats), FIPS 180-4 SHA-256,
// explicit __int128 overflow guards, reads raw PESPlib .txt + .cert.json[.gz] via zlib.
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#include <zlib.h>

namespace {

using i128 = __int128_t;

constexpr i128 I128_MAX = static_cast<i128>((static_cast<unsigned __int128>(1) << 127) - 1);
constexpr i128 I128_MIN = -I128_MAX - 1;

inline void require(bool cond, const std::string& msg) {
    if (!cond) throw std::runtime_error(msg);
}

inline i128 safe_add(i128 a, i128 b) {
    if (b > 0 && a > I128_MAX - b) throw std::runtime_error("i128 addition overflow");
    if (b < 0 && a < I128_MIN - b) throw std::runtime_error("i128 addition underflow");
    return a + b;
}

inline i128 safe_sub(i128 a, i128 b) {
    if (b == I128_MIN) throw std::runtime_error("i128 subtraction overflow");
    return safe_add(a, -b);
}

inline i128 safe_mul(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    bool neg = (a < 0) != (b < 0);
    unsigned __int128 ua = (a < 0) ? (static_cast<unsigned __int128>(-(a + 1)) + 1)
                                   : static_cast<unsigned __int128>(a);
    unsigned __int128 ub = (b < 0) ? (static_cast<unsigned __int128>(-(b + 1)) + 1)
                                   : static_cast<unsigned __int128>(b);
    unsigned __int128 lim = static_cast<unsigned __int128>(I128_MAX) + (neg ? 1u : 0u);
    if (ua > lim / ub) throw std::runtime_error("i128 multiplication overflow");
    unsigned __int128 prod = ua * ub;
    if (neg) {
        if (prod == static_cast<unsigned __int128>(I128_MAX) + 1u) return I128_MIN;
        return -static_cast<i128>(prod);
    }
    return static_cast<i128>(prod);
}

inline i128 floor_div(i128 a, i128 b) {
    require(b > 0, "floor_div requires positive divisor");
    i128 q = a / b;
    i128 r = a % b;
    if (r < 0) q -= 1;
    return q;
}

inline i128 ceil_div(i128 a, i128 b) {
    require(b > 0, "ceil_div requires positive divisor");
    return floor_div(safe_add(a, b - 1), b);
}

inline int64_t euclid_mod(i128 x, int64_t T) {
    require(T > 0, "Period T must be positive");
    i128 r = x % static_cast<i128>(T);
    if (r < 0) r += static_cast<i128>(T);
    return static_cast<int64_t>(r);
}

std::string i128_to_string(i128 v) {
    if (v == 0) return "0";
    bool neg = v < 0;
    unsigned __int128 u = neg ? (static_cast<unsigned __int128>(-(v + 1)) + 1)
                              : static_cast<unsigned __int128>(v);
    std::string s;
    while (u > 0) {
        s.push_back(static_cast<char>('0' + (u % 10)));
        u /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

// Standalone FIPS 180-4 SHA-256
class Sha256 {
public:
    Sha256() { reset(); }
    void reset() {
        state_ = {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
                  0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u};
        bitlen_ = 0;
        buflen_ = 0;
    }
    void update(const uint8_t* data, size_t len) {
        for (size_t i = 0; i < len; ++i) {
            buf_[buflen_++] = data[i];
            if (buflen_ == 64) {
                transform(buf_.data());
                bitlen_ += 512;
                buflen_ = 0;
            }
        }
    }
    std::string hex_digest() {
        uint64_t total_bits = bitlen_ + static_cast<uint64_t>(buflen_) * 8u;
        buf_[buflen_++] = 0x80u;
        if (buflen_ > 56) {
            while (buflen_ < 64) buf_[buflen_++] = 0;
            transform(buf_.data());
            buflen_ = 0;
        }
        while (buflen_ < 56) buf_[buflen_++] = 0;
        for (int i = 7; i >= 0; --i) {
            buf_[buflen_++] = static_cast<uint8_t>((total_bits >> (i * 8)) & 0xffu);
        }
        transform(buf_.data());
        std::ostringstream oss;
        oss << std::hex << std::setfill('0');
        for (uint32_t w : state_) oss << std::setw(8) << w;
        return oss.str();
    }
private:
    static inline uint32_t rotr(uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); }
    void transform(const uint8_t block[64]) {
        static constexpr uint32_t K[64] = {
            0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
            0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
            0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
            0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
            0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
            0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
            0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
            0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
        };
        uint32_t w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = (static_cast<uint32_t>(block[4*i]) << 24) |
                   (static_cast<uint32_t>(block[4*i+1]) << 16) |
                   (static_cast<uint32_t>(block[4*i+2]) << 8) |
                   static_cast<uint32_t>(block[4*i+3]);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=state_[0], b=state_[1], c=state_[2], d=state_[3];
        uint32_t e=state_[4], f=state_[5], g=state_[6], h=state_[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t temp1 = h + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t temp2 = S0 + maj;
            h = g; g = f; f = e; e = d + temp1;
            d = c; c = b; b = a; a = temp1 + temp2;
        }
        state_[0]+=a; state_[1]+=b; state_[2]+=c; state_[3]+=d;
        state_[4]+=e; state_[5]+=f; state_[6]+=g; state_[7]+=h;
    }
    std::array<uint32_t, 8> state_{};
    std::array<uint8_t, 64> buf_{};
    uint64_t bitlen_ = 0;
    size_t buflen_ = 0;
};

std::string read_file_bytes(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary);
    require(ifs.is_open(), "Cannot open file: " + path);
    std::ostringstream oss;
    oss << ifs.rdbuf();
    return oss.str();
}

std::string read_cert_text(const std::string& path) {
    std::string raw = read_file_bytes(path);
    bool is_gz = path.size() >= 3 && path.substr(path.size() - 3) == ".gz";
    if (!is_gz) return raw;

    require(!raw.empty(), "Gzip decompression error on " + path + ": empty gzip file");
    require(raw.size() <= static_cast<size_t>(std::numeric_limits<uInt>::max()),
            "Gzip input too large: " + path);

    z_stream zs{};
    zs.next_in = reinterpret_cast<Bytef*>(raw.data());
    zs.avail_in = static_cast<uInt>(raw.size());

    int init_rc = inflateInit2(&zs, 16 + MAX_WBITS);
    require(init_rc == Z_OK, "Gzip decompression error on " + path + ": inflateInit2 failed");

    struct ZGuard {
        z_stream* s;
        ~ZGuard() { inflateEnd(s); }
    } guard{&zs};

    std::string out;
    char buf[65536];
    while (true) {
        zs.next_out = reinterpret_cast<Bytef*>(buf);
        zs.avail_out = static_cast<uInt>(sizeof(buf));
        int rc = inflate(&zs, Z_NO_FLUSH);
        size_t have = sizeof(buf) - static_cast<size_t>(zs.avail_out);
        if (have > 0) out.append(buf, have);
        if (rc == Z_STREAM_END) {
            if (zs.avail_in == 0) break;
            int reset_rc = inflateReset(&zs);
            require(reset_rc == Z_OK,
                    "Gzip decompression error on " + path + ": inflateReset failed");
            continue;
        }
        if (rc != Z_OK) {
            std::string detail = zs.msg ? zs.msg : ("zlib code " + std::to_string(rc));
            throw std::runtime_error("Gzip decompression error on " + path + ": " + detail);
        }
    }
    return out;
}

struct Edge {
    int64_t src, dst, lo, hi, w;
    i128 span;
};

struct InstanceData {
    std::string sha256;
    size_t n_verts = 0;
    std::vector<Edge> edges;
};

inline bool is_space_or_tab(char c) {
    return c == ' ' || c == '\t';
}

inline bool is_ascii_digit(char c) {
    return c >= '0' && c <= '9';
}

int64_t parse_strict_int64(const std::string& s, const std::string& ctx) {
    size_t b = 0, e = s.size();
    while (b < e && is_space_or_tab(s[b])) ++b;
    while (e > b && is_space_or_tab(s[e - 1])) --e;
    require(b < e, "Empty integer token in " + ctx);
    std::string t = s.substr(b, e - b);
    size_t i = 0;
    if (t[0] == '-' || t[0] == '+') ++i;
    require(i < t.size(), "Sign without digits in " + ctx);
    for (; i < t.size(); ++i) {
        require(is_ascii_digit(t[i]),
                "Non-integer token '" + t + "' in " + ctx);
    }
    size_t idx = 0;
    long long val = std::stoll(t, &idx, 10);
    require(idx == t.size(), "Trailing chars in integer token '" + t + "' in " + ctx);
    return static_cast<int64_t>(val);
}

InstanceData parse_pesplib_instance(const std::string& path) {
    std::string raw = read_file_bytes(path);
    Sha256 sha;
    sha.update(reinterpret_cast<const uint8_t*>(raw.data()), raw.size());
    InstanceData inst;
    inst.sha256 = sha.hex_digest();

    std::unordered_set<int64_t> seen_ids;
    std::unordered_set<int64_t> verts;
    std::istringstream iss(raw);
    std::string line;
    size_t lineno = 0;
    while (std::getline(iss, line)) {
        ++lineno;
        if (!line.empty() && line.back() == '\r') line.pop_back();
        size_t b = 0, e = line.size();
        while (b < e && is_space_or_tab(line[b])) ++b;
        while (e > b && is_space_or_tab(line[e - 1])) --e;
        if (b == e || line[b] == '#') continue;
        std::string trimmed = line.substr(b, e - b);
        for (unsigned char ch : trimmed) {
            require(ch < 0x80u, "Non-ASCII byte on PESPlib line " + std::to_string(lineno));
        }
        std::vector<std::string> parts;
        size_t start = 0;
        while (true) {
            size_t semi = trimmed.find(';', start);
            if (semi == std::string::npos) {
                parts.push_back(trimmed.substr(start));
                break;
            }
            parts.push_back(trimmed.substr(start, semi - start));
            start = semi + 1;
        }
        require(parts.size() == 6, "Malformed PESPlib line " + std::to_string(lineno));
        std::string ctx = path + ":" + std::to_string(lineno);
        int64_t aid = parse_strict_int64(parts[0], ctx);
        int64_t src = parse_strict_int64(parts[1], ctx);
        int64_t dst = parse_strict_int64(parts[2], ctx);
        int64_t lo  = parse_strict_int64(parts[3], ctx);
        int64_t hi  = parse_strict_int64(parts[4], ctx);
        int64_t w   = parse_strict_int64(parts[5], ctx);
        require(aid > 0, "Non-positive activity ID at " + ctx);
        require(seen_ids.insert(aid).second, "Duplicate activity ID at " + ctx);
        require(src != dst, "Self-loop at " + ctx);
        require(lo <= hi, "Invalid bounds lo > hi at " + ctx);
        verts.insert(src);
        verts.insert(dst);
        i128 span = safe_sub(static_cast<i128>(hi), static_cast<i128>(lo));
        require(span >= 0, "Negative span at " + ctx);
        inst.edges.push_back({src, dst, lo, hi, w, span});
    }
    require(!inst.edges.empty(), "Empty instance file: " + path);
    inst.n_verts = verts.size();
    return inst;
}

struct CertCut {
    int64_t k = 0;
    std::vector<int64_t> edges;
    std::vector<int64_t> gammas;
    std::vector<int64_t> flipped;
};

struct ParsedCert {
    std::string format;
    std::string instance;
    std::string instance_sha256;
    int64_t T = 0;
    int64_t scale = 0;
    int64_t claimed_lb = 0;
    int64_t num_cuts = 0;
    std::vector<CertCut> cuts;
};

class StrictJsonParser {
public:
    explicit StrictJsonParser(const std::string& src) : s_(src), p_(0) {}

    ParsedCert parse_cert() {
        ParsedCert cert;
        skip_ws();
        expect('{');
        std::set<std::string> seen_keys;
        skip_ws();
        if (peek() != '}') {
            while (true) {
                skip_ws();
                std::string key = parse_string();
                require(seen_keys.insert(key).second, "Duplicate JSON key: " + key);
                skip_ws();
                expect(':');
                skip_ws();
                if (key == "format") cert.format = parse_string();
                else if (key == "instance") cert.instance = parse_string();
                else if (key == "instance_sha256") cert.instance_sha256 = parse_string();
                else if (key == "T") cert.T = parse_int64();
                else if (key == "scale") cert.scale = parse_int64();
                else if (key == "claimed_lb") cert.claimed_lb = parse_int64();
                else if (key == "num_cuts") cert.num_cuts = parse_int64();
                else if (key == "cuts") cert.cuts = parse_cuts();
                else throw std::runtime_error("Unexpected JSON key in certificate: " + key);
                skip_ws();
                if (peek() == ',') { ++p_; continue; }
                break;
            }
        }
        expect('}');
        skip_ws();
        require(p_ == s_.size(), "Trailing garbage after JSON root object");
        std::set<std::string> expected = {
            "format", "instance", "instance_sha256", "T", "scale", "claimed_lb", "num_cuts", "cuts"
        };
        require(seen_keys == expected, "Missing required certificate JSON keys");
        return cert;
    }

private:
    char peek() const {
        require(p_ < s_.size(), "Unexpected EOF in JSON");
        return s_[p_];
    }
    void skip_ws() {
        while (p_ < s_.size() && (s_[p_] == ' ' || s_[p_] == '\t' || s_[p_] == '\n' || s_[p_] == '\r')) ++p_;
    }
    void expect(char c) {
        require(peek() == c, std::string("Expected '") + c + "' in JSON");
        ++p_;
    }
    std::string parse_string() {
        expect('"');
        std::string out;
        while (p_ < s_.size()) {
            char c = s_[p_++];
            if (c == '"') return out;
            if (c == '\\') {
                require(p_ < s_.size(), "Truncated escape sequence in JSON string");
                char e = s_[p_++];
                switch (e) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    default: throw std::runtime_error("Unsupported escape in JSON string");
                }
            } else {
                require(static_cast<unsigned char>(c) >= 0x20u, "Unescaped control char in JSON string");
                out.push_back(c);
            }
        }
        throw std::runtime_error("Unterminated JSON string");
    }
    int64_t parse_int64() {
        skip_ws();
        size_t start = p_;
        if (p_ < s_.size() && s_[p_] == '-') ++p_;
        require(p_ < s_.size() && is_ascii_digit(s_[p_]),
                "Expected exact JSON integer");
        if (s_[p_] == '0') {
            ++p_;
            require(p_ == s_.size() || !is_ascii_digit(s_[p_]),
                    "Leading zero forbidden in JSON integer");
        } else {
            while (p_ < s_.size() && is_ascii_digit(s_[p_])) ++p_;
        }
        if (p_ < s_.size() && (s_[p_] == '.' || s_[p_] == 'e' || s_[p_] == 'E')) {
            throw std::runtime_error("Floating-point literal forbidden in exact certificate");
        }
        std::string tok = s_.substr(start, p_ - start);
        size_t idx = 0;
        long long val = std::stoll(tok, &idx, 10);
        require(idx == tok.size(), "Invalid integer literal: " + tok);
        return static_cast<int64_t>(val);
    }
    std::vector<int64_t> parse_int_array() {
        skip_ws();
        expect('[');
        std::vector<int64_t> arr;
        skip_ws();
        if (peek() != ']') {
            while (true) {
                arr.push_back(parse_int64());
                skip_ws();
                if (peek() == ',') { ++p_; continue; }
                break;
            }
        }
        expect(']');
        return arr;
    }
    std::vector<CertCut> parse_cuts() {
        skip_ws();
        expect('[');
        std::vector<CertCut> cuts;
        skip_ws();
        if (peek() != ']') {
            while (true) {
                skip_ws();
                expect('[');
                CertCut c;
                c.k = parse_int64();
                skip_ws(); expect(',');
                c.edges = parse_int_array();
                skip_ws(); expect(',');
                c.gammas = parse_int_array();
                skip_ws(); expect(',');
                c.flipped = parse_int_array();
                skip_ws(); expect(']');
                cuts.push_back(std::move(c));
                skip_ws();
                if (peek() == ',') { ++p_; continue; }
                break;
            }
        }
        expect(']');
        return cuts;
    }

    const std::string& s_;
    size_t p_;
};

struct VerifyResult {
    std::string instance;
    std::string instance_sha256;
    size_t events = 0;
    size_t activities = 0;
    int64_t T = 0;
    int64_t scale = 0;
    size_t num_cuts = 0;
    size_t total_nnz = 0;
    size_t flipped_terms = 0;
    size_t multi_gamma_terms = 0;
    size_t box_repair_arcs = 0;
    std::string exact_B;
    int64_t claimed_lb = 0;
    int64_t certified_lb = 0;
};

VerifyResult verify_single(const std::string& inst_path, const std::string& cert_path,
                           const std::string& expected_inst_sha = "") {
    InstanceData inst = parse_pesplib_instance(inst_path);
    const size_t m = inst.edges.size();
    if (!expected_inst_sha.empty()) {
        require(inst.sha256 == expected_inst_sha,
                "Instance SHA-256 mismatch for " + inst_path + ": got " + inst.sha256);
    }

    std::string raw_json = read_cert_text(cert_path);
    StrictJsonParser parser(raw_json);
    ParsedCert cert = parser.parse_cert();

    require(cert.format == "pesplib-flip-cert-v1", "Unsupported certificate format: " + cert.format);
    require(!cert.instance.empty(), "Empty instance name in certificate");
    for (unsigned char ch : cert.instance) {
        require((ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z') ||
                (ch >= '0' && ch <= '9') || ch == '_',
                "Invalid instance name (must match [A-Za-z0-9_]+)");
    }
    require(cert.instance_sha256 == inst.sha256,
            "Certificate instance_sha256 does not match raw instance SHA-256");
    require(cert.T == 60, "Expected T=60, got " + std::to_string(cert.T));
    require(cert.scale > 0, "Scale must be positive");
    require(cert.num_cuts >= 0 && static_cast<size_t>(cert.num_cuts) == cert.cuts.size(),
            "num_cuts does not match cuts.size()");

    std::vector<i128> red(m);
    for (size_t i = 0; i < m; ++i) {
        red[i] = safe_mul(static_cast<i128>(inst.edges[i].w), static_cast<i128>(cert.scale));
    }

    i128 B = 0;
    size_t total_nnz = 0;
    size_t flipped_terms = 0;
    size_t multi_gamma_terms = 0;

    std::unordered_map<int64_t, i128> flow;
    std::unordered_set<int64_t> seen_e;

    for (size_t ci = 0; ci < cert.cuts.size(); ++ci) {
        const CertCut& c = cert.cuts[ci];
        require(c.k > 0, "Cut " + std::to_string(ci) + ": k must be > 0");
        const size_t L = c.edges.size();
        require(L > 0 && c.gammas.size() == L && c.flipped.size() == L,
                "Cut " + std::to_string(ci) + ": invalid/mismatched array lengths");

        flow.clear();
        seen_e.clear();
        i128 sum_bound = 0;

        for (size_t j = 0; j < L; ++j) {
            int64_t ei = c.edges[j];
            int64_t gi = c.gammas[j];
            int64_t fi = c.flipped[j];
            require(ei >= 0 && static_cast<size_t>(ei) < m,
                    "Cut " + std::to_string(ci) + ": edge index out of range");
            require(seen_e.insert(ei).second,
                    "Cut " + std::to_string(ci) + ": duplicate edge index");
            require(gi != 0, "Cut " + std::to_string(ci) + ": zero gamma");
            require(fi == 0 || fi == 1, "Cut " + std::to_string(ci) + ": flip bit not in {0,1}");

            const Edge& e = inst.edges[static_cast<size_t>(ei)];
            flow[e.dst] = safe_add(flow[e.dst], static_cast<i128>(gi));
            flow[e.src] = safe_sub(flow[e.src], static_cast<i128>(gi));
            sum_bound = safe_add(sum_bound, safe_mul(static_cast<i128>(gi),
                                                     static_cast<i128>(fi ? e.hi : e.lo)));
            if (fi == 1) ++flipped_terms;
            if (gi > 1 || gi < -1) ++multi_gamma_terms;
        }

        for (const auto& kv : flow) {
            require(kv.second == 0,
                    "Cut " + std::to_string(ci) + ": flow conservation violated at vertex " +
                    std::to_string(kv.first));
        }

        int64_t alpha = euclid_mod(safe_sub(0, sum_bound), cert.T);
        require(alpha > 0 && alpha < cert.T,
                "Cut " + std::to_string(ci) + ": degenerate alpha=" + std::to_string(alpha));

        i128 rhs = safe_mul(static_cast<i128>(alpha), static_cast<i128>(cert.T - alpha));
        const i128 k128 = static_cast<i128>(c.k);

        for (size_t j = 0; j < L; ++j) {
            size_t ei = static_cast<size_t>(c.edges[j]);
            int64_t gi = c.gammas[j];
            int64_t fi = c.flipped[j];
            i128 span = inst.edges[ei].span;
            i128 ca = 0;
            if (fi == 0) {
                ca = (gi > 0)
                     ? safe_mul(static_cast<i128>(cert.T - alpha), static_cast<i128>(gi))
                     : safe_mul(static_cast<i128>(alpha), -static_cast<i128>(gi));
            } else {
                if (gi > 0) {
                    i128 mag = safe_mul(static_cast<i128>(alpha), static_cast<i128>(gi));
                    ca = -mag;
                    rhs = safe_sub(rhs, safe_mul(mag, span));
                } else {
                    i128 mag = safe_mul(static_cast<i128>(cert.T - alpha), -static_cast<i128>(gi));
                    ca = -mag;
                    rhs = safe_sub(rhs, safe_mul(mag, span));
                }
            }
            red[ei] = safe_sub(red[ei], safe_mul(k128, ca));
        }
        B = safe_add(B, safe_mul(k128, rhs));
        total_nnz += L;
    }

    size_t box_repair_arcs = 0;
    for (size_t i = 0; i < m; ++i) {
        if (red[i] < 0) {
            B = safe_add(B, safe_mul(red[i], inst.edges[i].span));
            ++box_repair_arcs;
        }
    }

    i128 cert_lb_128 = ceil_div(B, static_cast<i128>(cert.scale));
    require(cert_lb_128 >= std::numeric_limits<int64_t>::min() &&
            cert_lb_128 <= std::numeric_limits<int64_t>::max(),
            "Certified LB overflows int64");
    int64_t cert_lb = static_cast<int64_t>(cert_lb_128);
    require(cert.claimed_lb <= cert_lb,
            "Claimed LB " + std::to_string(cert.claimed_lb) +
            " exceeds certified exact bound " + std::to_string(cert_lb));

    VerifyResult res;
    res.instance = cert.instance;
    res.instance_sha256 = inst.sha256;
    res.events = inst.n_verts;
    res.activities = m;
    res.T = cert.T;
    res.scale = cert.scale;
    res.num_cuts = cert.cuts.size();
    res.total_nnz = total_nnz;
    res.flipped_terms = flipped_terms;
    res.multi_gamma_terms = multi_gamma_terms;
    res.box_repair_arcs = box_repair_arcs;
    res.exact_B = i128_to_string(B);
    res.claimed_lb = cert.claimed_lb;
    res.certified_lb = cert_lb;
    return res;
}

std::string json_escape(const std::string& s) {
    std::ostringstream out;
    for (unsigned char c : s) {
        switch (c) {
            case '"': out << "\\\""; break;
            case '\\': out << "\\\\"; break;
            case '\b': out << "\\b"; break;
            case '\f': out << "\\f"; break;
            case '\n': out << "\\n"; break;
            case '\r': out << "\\r"; break;
            case '\t': out << "\\t"; break;
            default:
                if (c < 0x20u) {
                    out << "\\u00" << std::hex << std::setw(2) << std::setfill('0')
                        << static_cast<unsigned int>(c) << std::dec;
                } else {
                    out << static_cast<char>(c);
                }
        }
    }
    return out.str();
}

std::string format_result_json(const VerifyResult& r, const std::string& ind) {
    std::ostringstream oss;
    oss << ind << "{\n"
        << ind << "  \"T\": " << r.T << ",\n"
        << ind << "  \"activities\": " << r.activities << ",\n"
        << ind << "  \"box_repair_arcs\": " << r.box_repair_arcs << ",\n"
        << ind << "  \"certified_lb\": " << r.certified_lb << ",\n"
        << ind << "  \"claimed_lb\": " << r.claimed_lb << ",\n"
        << ind << "  \"events\": " << r.events << ",\n"
        << ind << "  \"exact_B\": \"" << json_escape(r.exact_B) << "\",\n"
        << ind << "  \"flipped_terms\": " << r.flipped_terms << ",\n"
        << ind << "  \"instance\": \"" << json_escape(r.instance) << "\",\n"
        << ind << "  \"instance_sha256\": \"" << json_escape(r.instance_sha256) << "\",\n"
        << ind << "  \"multi_gamma_terms\": " << r.multi_gamma_terms << ",\n"
        << ind << "  \"num_cuts\": " << r.num_cuts << ",\n"
        << ind << "  \"scale\": " << r.scale << ",\n"
        << ind << "  \"total_nnz\": " << r.total_nnz << "\n"
        << ind << "}";
    return oss.str();
}

} // namespace

int main(int argc, char** argv) {
    try {
        if (argc == 3 && std::string(argv[1]) != "--batch") {
            VerifyResult r = verify_single(argv[1], argv[2]);
            std::cout << format_result_json(r, "") << "\n";
            return 0;
        }
        if ((argc == 5 || argc == 7) && std::string(argv[1]) == "--batch") {
            std::string tsv_path = argv[2];
            std::string raw_dir = argv[3];
            std::string certs_dir = argv[4];
            std::string out_path;
            if (argc == 7) {
                require(std::string(argv[5]) == "--out", "Expected --out flag");
                out_path = argv[6];
            }
            std::ifstream ifs(tsv_path);
            require(ifs.is_open(), "Cannot open TSV: " + tsv_path);
            std::vector<std::string> lines;
            std::string ln;
            while (std::getline(ifs, ln)) {
                if (!ln.empty() && ln.back() == '\r') ln.pop_back();
                if (!ln.empty()) lines.push_back(ln);
            }
            require(lines.size() == 23, "Expected 23 lines in TSV, got " + std::to_string(lines.size()));

            std::vector<VerifyResult> results;
            for (size_t i = 1; i < lines.size(); ++i) {
                std::vector<std::string> cols;
                std::stringstream ss(lines[i]);
                std::string tok;
                while (std::getline(ss, tok, '\t')) cols.push_back(tok);
                require(cols.size() == 10, "Malformed TSV row " + std::to_string(i));
                std::string inst = cols[0];
                std::string expected_sha = cols[4];
                std::string inst_path = raw_dir + "/" + inst + ".txt";
                std::string cert_path = certs_dir + "/" + inst + ".cert.json.gz";
                VerifyResult r = verify_single(inst_path, cert_path, expected_sha);
                require(r.instance == inst, "Instance name mismatch in cert for " + inst);
                results.push_back(std::move(r));
            }

            std::ostringstream oss;
            oss << "{\n"
                << "  \"format\": \"pesplib-flip-cert-v1\",\n"
                << "  \"instances_verified\": " << results.size() << ",\n"
                << "  \"results\": [\n";
            for (size_t i = 0; i < results.size(); ++i) {
                oss << format_result_json(results[i], "    ");
                if (i + 1 < results.size()) oss << ",";
                oss << "\n";
            }
            oss << "  ],\n"
                << "  \"verifier\": \"pesplib_exact_cpp20\"\n"
                << "}\n";

            if (!out_path.empty()) {
                std::ofstream ofs(out_path, std::ios::binary);
                require(ofs.is_open(), "Cannot write receipt: " + out_path);
                ofs << oss.str();
            }
            std::cout << "CPP20_VERIFIER_OK: verified " << results.size()
                      << "/22 PESPlib instances (exact __int128, zero solver).\n";
            return 0;
        }
        std::cerr << "Usage: verify_pesplib_cpp <inst.txt> <cert.json[.gz]> | "
                  << "--batch <tsv> <raw_dir> <certs_dir> [--out <json>]\n";
        return 2;
    } catch (const std::exception& ex) {
        std::cerr << "VERIFY_FAIL: " << ex.what() << "\n";
        return 1;
    }
}
