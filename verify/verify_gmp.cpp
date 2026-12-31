// Independent solver-free exact-Q verifier (Verifier A, C++20 + GMP + zlib).
// Single-read fail-closed SHA-256 pinning, strict gzip (zero trailing bytes),
// strict LF-only printable-ASCII MPS/SOL grammar identical to Verifier B,
// exact GMP mpq_t verification of all 761,450 constraints, dual crossing
// 7-clique enumeration (14-vertex + 175-vertex), Official Sol 1 & Sol 2
// audits, BermudaScope exact tolerance formula, and full cross-verification
// against lean/KauruData.lean.

#include <gmp.h>
#include <zlib.h>

#include <algorithm>
#include <array>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

struct VerifyError : public std::runtime_error {
    explicit VerifyError(const std::string& m) : std::runtime_error(m) {}
};

void need(bool cond, const std::string& msg) {
    if (!cond) throw VerifyError(msg);
}

// ---------------------------------------------------------------------------
// Self-contained FIPS 180-4 SHA-256
// ---------------------------------------------------------------------------
std::string sha256_hex(const uint8_t* data, size_t len) {
    static constexpr uint32_t K[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
    };
    uint32_t h[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    auto rotr = [](uint32_t x, uint32_t n) -> uint32_t { return (x >> n) | (x << (32u - n)); };
    auto compress = [&](const uint8_t blk[64]) {
        uint32_t w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = (static_cast<uint32_t>(blk[4 * i]) << 24) |
                   (static_cast<uint32_t>(blk[4 * i + 1]) << 16) |
                   (static_cast<uint32_t>(blk[4 * i + 2]) << 8) |
                   static_cast<uint32_t>(blk[4 * i + 3]);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            hh = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d;
        h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    };

    size_t pos = 0;
    while (pos + 64 <= len) {
        compress(data + pos);
        pos += 64;
    }
    uint8_t tail[128];
    std::memset(tail, 0, sizeof(tail));
    size_t rem = len - pos;
    if (rem > 0) std::memcpy(tail, data + pos, rem);
    tail[rem] = 0x80u;
    size_t total_tail = (rem + 9 <= 64) ? 64 : 128;
    uint64_t bitlen = static_cast<uint64_t>(len) * 8ULL;
    for (int i = 0; i < 8; ++i) {
        tail[total_tail - 1 - i] = static_cast<uint8_t>((bitlen >> (8 * i)) & 0xFFu);
    }
    compress(tail);
    if (total_tail == 128) compress(tail + 64);

    static constexpr char hex[] = "0123456789abcdef";
    std::string out(64, '0');
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            out[static_cast<size_t>(i * 8 + j)] = hex[(h[i] >> (28 - 4 * j)) & 0xFu];
        }
    }
    return out;
}

// ---------------------------------------------------------------------------
// RAII GMP Rational wrapper
// ---------------------------------------------------------------------------
struct Rat {
    mpq_t q;
    Rat() { mpq_init(q); }
    explicit Rat(long n, unsigned long d = 1) {
        mpq_init(q);
        mpq_set_si(q, n, d);
        mpq_canonicalize(q);
    }
    Rat(const Rat& o) {
        mpq_init(q);
        mpq_set(q, o.q);
    }
    Rat(Rat&& o) noexcept {
        mpq_init(q);
        mpq_swap(q, o.q);
    }
    Rat& operator=(const Rat& o) {
        if (this != &o) mpq_set(q, o.q);
        return *this;
    }
    Rat& operator=(Rat&& o) noexcept {
        if (this != &o) mpq_swap(q, o.q);
        return *this;
    }
    ~Rat() { mpq_clear(q); }

    bool operator==(const Rat& o) const { return mpq_equal(q, o.q) != 0; }
    bool operator!=(const Rat& o) const { return mpq_equal(q, o.q) == 0; }
    bool operator<(const Rat& o) const { return mpq_cmp(q, o.q) < 0; }
    bool operator<=(const Rat& o) const { return mpq_cmp(q, o.q) <= 0; }
    bool operator>(const Rat& o) const { return mpq_cmp(q, o.q) > 0; }
    bool operator>=(const Rat& o) const { return mpq_cmp(q, o.q) >= 0; }
    int sgn() const { return mpq_sgn(q); }
    double to_double() const { return mpq_get_d(q); }

    std::string to_string() const {
        char* num_s = mpz_get_str(nullptr, 10, mpq_numref(q));
        char* den_s = mpz_get_str(nullptr, 10, mpq_denref(q));
        std::string res = std::string(num_s) + "/" + std::string(den_s);
        void (*freefunc)(void*, size_t);
        mp_get_memory_functions(nullptr, nullptr, &freefunc);
        freefunc(num_s, std::strlen(num_s) + 1);
        freefunc(den_s, std::strlen(den_s) + 1);
        return res;
    }

    std::string to_string_compact() const {
        if (mpz_cmp_ui(mpq_denref(q), 1) == 0) {
            char* num_s = mpz_get_str(nullptr, 10, mpq_numref(q));
            std::string res(num_s);
            void (*freefunc)(void*, size_t);
            mp_get_memory_functions(nullptr, nullptr, &freefunc);
            freefunc(num_s, std::strlen(num_s) + 1);
            return res;
        }
        return to_string();
    }
};

static constexpr size_t MAX_NUM_TOKEN_LEN = 256;

// Strict numeric literal grammar identical to Verifier B:
// length <= 256, ^[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][+-]?[0-9]+)?$, |exp| < 10^5
Rat parse_exact_rat(const std::string& s, const std::string& ctx) {
    need(!s.empty() && s.size() <= MAX_NUM_TOKEN_LEN,
         "INVALID_NUMERIC_LITERAL(" + ctx + "): length " + std::to_string(s.size()));
    size_t i = 0;
    bool neg = false;
    if (s[i] == '+' || s[i] == '-') {
        neg = (s[i] == '-');
        ++i;
    }
    std::string digits;
    size_t int_digits = 0;
    size_t frac_digits = 0;
    while (i < s.size() && s[i] >= '0' && s[i] <= '9') {
        digits.push_back(s[i++]);
        ++int_digits;
    }
    if (i < s.size() && s[i] == '.') {
        ++i;
        while (i < s.size() && s[i] >= '0' && s[i] <= '9') {
            digits.push_back(s[i++]);
            ++frac_digits;
        }
    }
    need(int_digits + frac_digits > 0, "INVALID_NUMERIC_LITERAL(" + ctx + "): " + s);
    long exp10 = -static_cast<long>(frac_digits);
    if (i < s.size() && (s[i] == 'e' || s[i] == 'E')) {
        ++i;
        bool eneg = false;
        if (i < s.size() && (s[i] == '+' || s[i] == '-')) {
            eneg = (s[i] == '-');
            ++i;
        }
        size_t edigits = 0;
        long eval = 0;
        while (i < s.size() && s[i] >= '0' && s[i] <= '9') {
            if (eval < 1000000) eval = eval * 10 + (s[i] - '0');
            ++i;
            ++edigits;
        }
        need(edigits > 0 && eval < 100000, "INVALID_NUMERIC_LITERAL(" + ctx + "): " + s);
        exp10 += eneg ? -eval : eval;
    }
    need(i == s.size(), "INVALID_NUMERIC_LITERAL(" + ctx + "): " + s);

    Rat r;
    mpz_t num, den, p10;
    mpz_init_set_str(num, digits.c_str(), 10);
    if (neg) mpz_neg(num, num);
    mpz_init_set_ui(den, 1);
    mpz_init(p10);
    if (exp10 > 0) {
        mpz_ui_pow_ui(p10, 10, static_cast<unsigned long>(exp10));
        mpz_mul(num, num, p10);
    } else if (exp10 < 0) {
        mpz_ui_pow_ui(p10, 10, static_cast<unsigned long>(-exp10));
        mpz_mul(den, den, p10);
    }
    mpq_set_num(r.q, num);
    mpq_set_den(r.q, den);
    mpq_canonicalize(r.q);
    mpz_clear(num);
    mpz_clear(den);
    mpz_clear(p10);
    return r;
}

bool is_lower_hex64(const std::string& s) {
    if (s.size() != 64) return false;
    for (char c : s) {
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return false;
    }
    return true;
}

std::map<std::string, std::string> load_pins(bool has_pins, const std::string& pins_path) {
    if (!has_pins) {
        return {
            {"neos-3634244-kauru.mps.gz", "e805d533f2216a6ba683e186b730c517cbd22425f730077d51269ca9c03ad87f"},
            {"neos-3634244-kauru.sol1.gz", "8131b40e68d59418025088becf21b24326a0d12f8ed9a8f482ee92515ff85589"},
            {"neos-3634244-kauru.sol2.gz", "e161345eb7022159c2a8bda2ce70b8dd34d6856016d1a51281fcae3d0b2938a4"}
        };
    }
    need(!pins_path.empty(), "EMPTY_PINS_PATH");
    std::ifstream f(pins_path, std::ios::binary);
    need(static_cast<bool>(f), "CANNOT_OPEN_PINS: " + pins_path);
    std::ostringstream ss;
    ss << f.rdbuf();
    std::string raw = ss.str();
    need(!raw.empty(), "BAD_PINS_HEADER");
    for (size_t i = 0; i < raw.size(); ++i) {
        unsigned char c = static_cast<unsigned char>(raw[i]);
        need(c != '\r', "BAD_PINS_CR");
        need(c == '\n' || c == '\t' || (c >= 0x20 && c <= 0x7E), "BAD_PINS_CHAR");
    }
    std::vector<std::string> lines;
    size_t pos = 0;
    while (pos < raw.size()) {
        size_t nl = raw.find('\n', pos);
        if (nl == std::string::npos) {
            lines.push_back(raw.substr(pos));
            break;
        }
        lines.push_back(raw.substr(pos, nl - pos));
        pos = nl + 1;
    }
    need(lines.size() >= 2 && lines[0] == "file\tsha256\turl", "BAD_PINS_HEADER");
    std::map<std::string, std::string> pins;
    for (size_t li = 1; li < lines.size(); ++li) {
        const std::string& line = lines[li];
        need(!line.empty(), "BAD_PINS_ROW");
        size_t t1 = line.find('\t');
        size_t t2 = (t1 == std::string::npos) ? std::string::npos : line.find('\t', t1 + 1);
        need(t1 != std::string::npos && t2 != std::string::npos && line.find('\t', t2 + 1) == std::string::npos,
             "BAD_PINS_ROW");
        std::string fname = line.substr(0, t1);
        std::string digest = line.substr(t1 + 1, t2 - t1 - 1);
        std::string url = line.substr(t2 + 1);
        need(!fname.empty() && fname.find(' ') == std::string::npos, "BAD_PINS_ROW");
        need(!url.empty() && url.find(' ') == std::string::npos, "BAD_PINS_URL");
        need(is_lower_hex64(digest), "BAD_PINS_SHA256: " + fname);
        need(pins.find(fname) == pins.end(), "DUPLICATE_PINS_FILE: " + fname);
        pins.emplace(std::move(fname), std::move(digest));
    }
    static const std::set<std::string> kExpectedPinFiles = {
        "neos-3634244-kauru.mps.gz",
        "neos-3634244-kauru.sol1.gz",
        "neos-3634244-kauru.sol2.gz",
    };
    need(pins.size() == kExpectedPinFiles.size(), "INCOMPLETE_OR_EXTRA_PINS_FILES");
    for (const auto& ef : kExpectedPinFiles) {
        need(pins.find(ef) != pins.end(), "INCOMPLETE_OR_EXTRA_PINS_FILES");
    }
    return pins;
}

struct LoadedFile {
    std::string text;
    std::string sha256;
    bool unpinned = false;
};

LoadedFile read_and_gunzip_strict(const std::string& path, const std::string& expected_sha,
                                  bool allow_unpinned, const std::string& label, bool require_final_lf) {
    std::ifstream f(path, std::ios::binary | std::ios::ate);
    need(static_cast<bool>(f), "CANNOT_OPEN(" + label + "): " + path);
    std::streamsize sz = f.tellg();
    need(sz > 0, "EMPTY_GZIP(" + label + ")");
    need(static_cast<uint64_t>(sz) <= static_cast<uint64_t>(std::numeric_limits<uInt>::max()),
         "GZIP_INPUT_TOO_LARGE(" + label + ")");
    f.seekg(0, std::ios::beg);
    std::vector<uint8_t> raw(static_cast<size_t>(sz));
    need(static_cast<bool>(f.read(reinterpret_cast<char*>(raw.data()), sz)), "READ_FAIL(" + label + ")");

    LoadedFile out;
    out.sha256 = sha256_hex(raw.data(), raw.size());
    if (out.sha256 != expected_sha) {
        if (!allow_unpinned) {
            throw VerifyError("SHA256_MISMATCH(" + label + "): got " + out.sha256 + ", expected " + expected_sha);
        }
        out.unpinned = true;
    }

    z_stream zs{};
    need(inflateInit2(&zs, 16 + MAX_WBITS) == Z_OK, "ZLIB_INIT_FAIL(" + label + ")");
    need(raw.size() <= static_cast<size_t>(std::numeric_limits<uInt>::max()),
         "GZIP_INPUT_TOO_LARGE(" + label + ")");
    zs.next_in = raw.data();
    zs.avail_in = static_cast<uInt>(raw.size());
    std::vector<char> buf(1 << 20);
    std::string decompressed;
    int ret = Z_OK;
    while (ret == Z_OK) {
        zs.next_out = reinterpret_cast<Bytef*>(buf.data());
        zs.avail_out = static_cast<uInt>(buf.size());
        ret = inflate(&zs, Z_NO_FLUSH);
        if (ret != Z_OK && ret != Z_STREAM_END) {
            inflateEnd(&zs);
            throw VerifyError("GZIP_DECOMPRESS_ERROR(" + label + ")");
        }
        size_t got = buf.size() - zs.avail_out;
        decompressed.append(buf.data(), got);
    }
    uInt leftover = zs.avail_in;
    inflateEnd(&zs);
    need(ret == Z_STREAM_END, "GZIP_TRUNCATED(" + label + ")");
    need(leftover == 0, "GZIP_TRAILING_BYTES(" + label + "): " + std::to_string(leftover));

    need(!decompressed.empty(), "EMPTY_FILE(" + label + ")");
    if (require_final_lf) {
        need(decompressed.back() == '\n', "MISSING_FINAL_LF(" + label + ")");
    }
    for (size_t i = 0; i < decompressed.size(); ++i) {
        unsigned char c = static_cast<unsigned char>(decompressed[i]);
        if (c == '\r') throw VerifyError("CR_FORBIDDEN(" + label + ")");
        if (c != '\n' && !(c >= 0x20 && c <= 0x7E)) {
            throw VerifyError("NON_PRINTABLE_ASCII(" + label + ") at offset " + std::to_string(i));
        }
    }
    out.text = std::move(decompressed);
    return out;
}

std::vector<std::string_view> split_ws(std::string_view s) {
    std::vector<std::string_view> out;
    size_t i = 0;
    while (i < s.size()) {
        while (i < s.size() && s[i] == ' ') ++i;
        if (i >= s.size()) break;
        size_t start = i;
        while (i < s.size() && s[i] != ' ') ++i;
        out.push_back(s.substr(start, i - start));
    }
    return out;
}

struct SolAudit {
    Rat objective;
    Rat max_row_viol;
    int num_non_binary = 0;
    Rat max_int_viol;
    int exact_ones = 0;
    int tight_pair_rows = 0;
    bool rounded_sizes_ok = false;
    Rat rounded_diam;
    std::array<int, 175> v_cluster{};
};

std::string format_scaled9(int64_t val_int, int decimals) {
    int64_t q = val_int / 1000000000LL;
    int64_t r = val_int % 1000000000LL;
    std::ostringstream oss;
    oss << std::setw(9) << std::setfill('0') << r;
    std::string frac9 = oss.str();
    if (decimals < 9) {
        for (int i = decimals; i < 9; ++i) {
            need(frac9[static_cast<size_t>(i)] == '0', "NONZERO_TRUNCATION");
        }
        frac9.resize(static_cast<size_t>(decimals));
    }
    return std::to_string(q) + "." + frac9;
}

static constexpr size_t MAX_LEAN_NAT_DIGITS = 32;

inline bool is_ascii_ws(char c) {
    return c == ' ' || c == '\t' || c == '\n';
}

inline bool is_ascii_digit(char c) {
    return c >= '0' && c <= '9';
}

inline bool is_ascii_alpha(char c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z');
}

inline bool is_ascii_ident_cont(char c) {
    return is_ascii_alpha(c) || is_ascii_digit(c) || c == '_';
}

struct BigNat {
    mpz_t z;
    BigNat() { mpz_init(z); }
    explicit BigNat(int64_t v) {
        need(v >= 0, "BIGNAT_NEG");
        mpz_init(z);
        mpz_set_ui(z, static_cast<unsigned long>(v));
    }
    BigNat(const BigNat& o) { mpz_init_set(z, o.z); }
    BigNat& operator=(const BigNat& o) {
        if (this != &o) mpz_set(z, o.z);
        return *this;
    }
    BigNat(BigNat&& o) noexcept {
        mpz_init(z);
        mpz_swap(z, o.z);
    }
    BigNat& operator=(BigNat&& o) noexcept {
        if (this != &o) mpz_swap(z, o.z);
        return *this;
    }
    ~BigNat() { mpz_clear(z); }
    static BigNat from_dec(const std::string& t) {
        need(!t.empty(), "BAD_LEAN_WTREE: empty num");
        need(t.size() <= MAX_LEAN_NAT_DIGITS, "BAD_LEAN_WTREE: nat literal too long");
        for (char c : t) need(is_ascii_digit(c), "BAD_LEAN_WTREE: expected Nat");
        BigNat out;
        need(mpz_set_str(out.z, t.c_str(), 10) == 0, "BAD_LEAN_WTREE: bad Nat");
        return out;
    }
    bool operator<(const BigNat& o) const { return mpz_cmp(z, o.z) < 0; }
    bool cmp_ui_eq(unsigned long v) const { return mpz_cmp_ui(z, v) == 0; }
    bool cmp_ui_le(unsigned long v) const { return mpz_cmp_ui(z, v) <= 0; }
    bool is_positive() const { return mpz_sgn(z) > 0; }
    bool fits_i64() const {
        return mpz_sgn(z) >= 0 && mpz_cmp_ui(z, static_cast<unsigned long>(std::numeric_limits<int64_t>::max())) <= 0;
    }
    int64_t to_i64() const {
        need(fits_i64(), "BIGNAT_I64_OVERFLOW");
        return static_cast<int64_t>(mpz_get_ui(z));
    }
};

constexpr int MAX_LEAN_PAREN_DEPTH = 64;

void validate_strict_utf8(const std::string& raw, const std::string& err_code) {
    const size_t n = raw.size();
    size_t i = 0;
    while (i < n) {
        unsigned char b0 = static_cast<unsigned char>(raw[i]);
        if (b0 <= 0x7F) {
            ++i;
        } else if (b0 >= 0xC2 && b0 <= 0xDF) {
            need(i + 1 < n, err_code);
            unsigned char b1 = static_cast<unsigned char>(raw[i + 1]);
            need(b1 >= 0x80 && b1 <= 0xBF, err_code);
            i += 2;
        } else if (b0 == 0xE0) {
            need(i + 2 < n, err_code);
            unsigned char b1 = static_cast<unsigned char>(raw[i + 1]);
            unsigned char b2 = static_cast<unsigned char>(raw[i + 2]);
            need(b1 >= 0xA0 && b1 <= 0xBF && b2 >= 0x80 && b2 <= 0xBF, err_code);
            i += 3;
        } else if ((b0 >= 0xE1 && b0 <= 0xEC) || (b0 >= 0xEE && b0 <= 0xEF)) {
            need(i + 2 < n, err_code);
            unsigned char b1 = static_cast<unsigned char>(raw[i + 1]);
            unsigned char b2 = static_cast<unsigned char>(raw[i + 2]);
            need(b1 >= 0x80 && b1 <= 0xBF && b2 >= 0x80 && b2 <= 0xBF, err_code);
            i += 3;
        } else if (b0 == 0xED) {
            need(i + 2 < n, err_code);
            unsigned char b1 = static_cast<unsigned char>(raw[i + 1]);
            unsigned char b2 = static_cast<unsigned char>(raw[i + 2]);
            need(b1 >= 0x80 && b1 <= 0x9F && b2 >= 0x80 && b2 <= 0xBF, err_code);
            i += 3;
        } else if (b0 == 0xF0) {
            need(i + 3 < n, err_code);
            unsigned char b1 = static_cast<unsigned char>(raw[i + 1]);
            unsigned char b2 = static_cast<unsigned char>(raw[i + 2]);
            unsigned char b3 = static_cast<unsigned char>(raw[i + 3]);
            need(b1 >= 0x90 && b1 <= 0xBF && b2 >= 0x80 && b2 <= 0xBF && b3 >= 0x80 && b3 <= 0xBF, err_code);
            i += 4;
        } else if (b0 >= 0xF1 && b0 <= 0xF3) {
            need(i + 3 < n, err_code);
            unsigned char b1 = static_cast<unsigned char>(raw[i + 1]);
            unsigned char b2 = static_cast<unsigned char>(raw[i + 2]);
            unsigned char b3 = static_cast<unsigned char>(raw[i + 3]);
            need(b1 >= 0x80 && b1 <= 0xBF && b2 >= 0x80 && b2 <= 0xBF && b3 >= 0x80 && b3 <= 0xBF, err_code);
            i += 4;
        } else if (b0 == 0xF4) {
            need(i + 3 < n, err_code);
            unsigned char b1 = static_cast<unsigned char>(raw[i + 1]);
            unsigned char b2 = static_cast<unsigned char>(raw[i + 2]);
            unsigned char b3 = static_cast<unsigned char>(raw[i + 3]);
            need(b1 >= 0x80 && b1 <= 0x8F && b2 >= 0x80 && b2 <= 0xBF && b3 >= 0x80 && b3 <= 0xBF, err_code);
            i += 4;
        } else {
            throw VerifyError(err_code);
        }
    }
}

struct WNode {
    bool is_leaf = true;
    BigNat val_or_mid;
    std::shared_ptr<WNode> left;
    std::shared_ptr<WNode> right;
};

std::shared_ptr<WNode> parse_wtree_expr(
    const std::string& expr_text,
    const std::unordered_map<std::string, std::shared_ptr<WNode>>& env,
    std::unordered_set<std::string>* used_env = nullptr) {
    std::vector<std::string> toks;
    size_t i = 0;
    while (i < expr_text.size()) {
        char ch = expr_text[i];
        if (is_ascii_ws(ch)) { ++i; continue; }
        if (ch == '(' || ch == ')') {
            toks.emplace_back(1, ch);
            ++i;
        } else if (is_ascii_digit(ch)) {
            size_t j = i;
            while (j < expr_text.size() && is_ascii_digit(expr_text[j])) ++j;
            toks.push_back(expr_text.substr(i, j - i));
            i = j;
        } else if (is_ascii_alpha(ch) || ch == '_') {
            size_t j = i;
            while (j < expr_text.size() && is_ascii_ident_cont(expr_text[j])) ++j;
            toks.push_back(expr_text.substr(i, j - i));
            i = j;
        } else {
            throw VerifyError("BAD_LEAN_WTREE: unexpected char");
        }
    }
    size_t pos = 0;
    auto parse_atom = [&](auto&& self, bool allow_bare, int paren_depth) -> std::shared_ptr<WNode> {
        need(pos < toks.size(), "BAD_LEAN_WTREE: unexpected EOF");
        const std::string& tok = toks[pos];
        if (tok == "(") {
            need(paren_depth < MAX_LEAN_PAREN_DEPTH, "LEAN_PAREN_DEPTH_EXCEEDED");
            ++pos;
            auto nd = self(self, true, paren_depth + 1);
            need(pos < toks.size() && toks[pos] == ")", "BAD_LEAN_WTREE: missing rparen");
            ++pos;
            return nd;
        }
        if (tok == "L") {
            need(allow_bare, "BAD_LEAN_WTREE: unparenthesized L");
            ++pos;
            need(pos < toks.size(), "BAD_LEAN_WTREE: expected Nat after L");
            auto nd = std::make_shared<WNode>();
            nd->is_leaf = true;
            nd->val_or_mid = BigNat::from_dec(toks[pos++]);
            return nd;
        }
        if (tok == "N") {
            need(allow_bare, "BAD_LEAN_WTREE: unparenthesized N");
            ++pos;
            need(pos < toks.size(), "BAD_LEAN_WTREE: expected mid after N");
            auto nd = std::make_shared<WNode>();
            nd->is_leaf = false;
            nd->val_or_mid = BigNat::from_dec(toks[pos++]);
            nd->left = self(self, false, paren_depth);
            nd->right = self(self, false, paren_depth);
            return nd;
        }
        auto it = env.find(tok);
        need(it != env.end(), "BAD_LEAN_WTREE: unknown token " + tok);
        if (used_env) used_env->insert(tok);
        ++pos;
        return it->second;
    };
    auto root = parse_atom(parse_atom, true, 0);
    need(pos == toks.size(), "BAD_LEAN_WTREE: trailing tokens");
    return root;
}

void validate_wtree_structure(const std::shared_ptr<WNode>& root,
                              int64_t expected_domain_size,
                              uint64_t min_leaf,
                              uint64_t max_leaf,
                              int max_depth,
                              const std::string& err_tag) {
    int64_t leaf_count = 0;
    auto dfs = [&](auto&& self, const WNode* nd, int64_t lo, int64_t hi, int depth) -> void {
        need(nd != nullptr && depth <= max_depth, err_tag + ": WTREE_DEPTH_EXCEEDED");
        if (nd->is_leaf) {
            need(nd->val_or_mid.fits_i64(), err_tag + ": WTREE_LEAF_DOMAIN");
            uint64_t v = static_cast<uint64_t>(nd->val_or_mid.to_i64());
            need(v >= min_leaf && v <= max_leaf, err_tag + ": WTREE_LEAF_DOMAIN");
            need(lo + 1 == hi, err_tag + ": WTREE_BST_INTERVAL");
            ++leaf_count;
            return;
        }
        need(nd->val_or_mid.fits_i64(), err_tag + ": WTREE_MID_OUT_OF_RANGE");
        int64_t mid = nd->val_or_mid.to_i64();
        need(mid > lo && mid < hi, err_tag + ": WTREE_UNREACHABLE_OR_BAD_MID");
        self(self, nd->left.get(), lo, mid, depth + 1);
        self(self, nd->right.get(), mid, hi, depth + 1);
    };
    dfs(dfs, root.get(), 0, expected_domain_size, 0);
    need(leaf_count == expected_domain_size, err_tag + ": WTREE_LEAF_COUNT_MISMATCH");
}

const BigNat& eval_wtree(const std::shared_ptr<WNode>& root, int64_t key) {
    BigNat kbig(key);
    const WNode* cur = root.get();
    while (!cur->is_leaf) {
        cur = (kbig < cur->val_or_mid) ? cur->left.get() : cur->right.get();
    }
    return cur->val_or_mid;
}

std::string strip_lean_comments(const std::string& src) {
    for (char c : src) {
        need(c != '\r', "CR_FORBIDDEN_IN_LEAN_DATA");
    }
    std::string out;
    out.reserve(src.size());
    size_t i = 0;
    const size_t n = src.size();
    int depth = 0;
    while (i < n) {
        if (depth == 0 && i + 1 < n && src[i] == '-' && src[i + 1] == '-') {
            i += 2;
            while (i < n && src[i] != '\n') ++i;
        } else if (i + 1 < n && src[i] == '/' && src[i + 1] == '-') {
            ++depth;
            i += 2;
        } else if (depth > 0 && i + 1 < n && src[i] == '-' && src[i + 1] == '/') {
            --depth;
            if (depth == 0) out.push_back(' ');
            i += 2;
        } else if (depth == 0) {
            out.push_back(src[i]);
            ++i;
        } else {
            if (src[i] == '\n') out.push_back('\n');
            ++i;
        }
    }
    need(depth == 0, "UNCLOSED_LEAN_BLOCK_COMMENT");
    return out;
}

std::string normalize_lean_ws(const std::string& s) {
    std::string out;
    out.reserve(s.size());
    bool in_ws = true;
    for (char c : s) {
        if (is_ascii_ws(c)) {
            if (!in_ws) {
                out.push_back(' ');
                in_ws = true;
            }
        } else {
            out.push_back(c);
            in_ws = false;
        }
    }
    if (!out.empty() && out.back() == ' ') out.pop_back();
    return out;
}

bool is_lean_toplevel_starter(const std::string& trimmed) {
    if (trimmed.rfind("@[", 0) == 0) return true;
    size_t j = 0;
    while (j < trimmed.size() && is_ascii_ident_cont(trimmed[j])) ++j;
    if (j == 0) return false;
    if (j < trimmed.size() && !(trimmed[j] == ' ' || trimmed[j] == '\t')) return false;
    std::string kw = trimmed.substr(0, j);
    static const std::unordered_set<std::string> kTopKws = {
        "def", "theorem", "structure", "inductive", "abbrev",
        "namespace", "end", "import", "module", "section",
        "private", "public", "notation", "macro", "syntax",
        "open", "axiom", "opaque", "class", "instance",
        "local", "scoped", "attribute"
    };
    return kTopKws.count(kw) > 0;
}

std::vector<std::string> split_lean_declarations(const std::string& clean) {
    std::vector<std::string> decls;
    size_t pos = 0;
    while (pos <= clean.size()) {
        size_t nl = clean.find('\n', pos);
        std::string raw_line = (nl == std::string::npos) ? clean.substr(pos) : clean.substr(pos, nl - pos);
        size_t s = 0;
        while (s < raw_line.size() && (raw_line[s] == ' ' || raw_line[s] == '\t')) ++s;
        size_t e = raw_line.size();
        while (e > s && (raw_line[e - 1] == ' ' || raw_line[e - 1] == '\t')) --e;
        if (s < e) {
            std::string trimmed = raw_line.substr(s, e - s);
            if (is_lean_toplevel_starter(trimmed)) {
                decls.push_back(std::move(trimmed));
            } else {
                need(!decls.empty(), "BAD_LEAN_TOPLEVEL: unexpected leading continuation");
                decls.back().push_back('\n');
                decls.back().append(trimmed);
            }
        }
        if (nl == std::string::npos) break;
        pos = nl + 1;
    }
    return decls;
}

bool parse_lean_def_header(const std::string& raw_decl,
                           std::string& out_name,
                           std::string& out_type,
                           std::string& out_rhs) {
    size_t i = 0;
    const size_t n = raw_decl.size();
    auto skip_ws = [&]() {
        while (i < n && is_ascii_ws(raw_decl[i])) ++i;
    };
    auto read_ident = [&](std::string& dst) -> bool {
        size_t s = i;
        while (i < n && is_ascii_ident_cont(raw_decl[i])) ++i;
        if (i == s) return false;
        dst = raw_decl.substr(s, i - s);
        return true;
    };
    skip_ws();
    std::string kw;
    if (!read_ident(kw) || kw != "def") return false;
    size_t after_kw = i;
    skip_ws();
    if (i == after_kw) return false;
    if (!read_ident(out_name)) return false;
    skip_ws();
    if (i >= n || raw_decl[i] != ':') return false;
    ++i;
    skip_ws();
    if (!read_ident(out_type)) return false;
    skip_ws();
    if (i + 1 >= n || raw_decl[i] != ':' || raw_decl[i + 1] != '=') return false;
    i += 2;
    skip_ws();
    size_t end = n;
    while (end > i && is_ascii_ws(raw_decl[end - 1])) --end;
    out_rhs = raw_decl.substr(i, end - i);
    return !out_rhs.empty();
}

void parse_lean_data(const std::string& path,
                     std::vector<int64_t>& weights,
                     std::vector<int>& in_a,
                     std::vector<int>& sol1_cl) {
    std::ifstream f(path, std::ios::binary);
    need(static_cast<bool>(f), "CANNOT_OPEN_LEAN_DATA: " + path);
    std::ostringstream ss;
    ss << f.rdbuf();
    std::string raw_lean = ss.str();
    validate_strict_utf8(raw_lean, "INVALID_UTF8_LEAN_DATA");
    std::string clean = strip_lean_comments(raw_lean);
    std::vector<std::string> decls = split_lean_declarations(clean);

    static const std::array<const char*, 9> kPrefixDecls = {{
        "import Init",
        "namespace KauruData",
        "inductive WTree where | leaf (v : Nat) | node (mid : Nat) (l r : WTree)",
        "abbrev L := WTree.leaf",
        "abbrev N := WTree.node",
        "def WTree.get : WTree \xE2\x86\x92 Nat \xE2\x86\x92 Nat | .leaf v, _ => v | .node m l r, k => match Nat.blt k m with | true => l.get k | false => r.get k",
        "def SCALE : Nat := 1000000000",
        "def THRESH_INT : Nat := 1398015685900",
        "def pairIdx (u v : Nat) : Nat := u * 175 - u * (u + 1) / 2 + (v - u - 1)",
    }};
    static const std::array<const char*, 7> kSuffixDecls = {{
        "def weightIntNat (u v : Nat) : Nat := match Nat.blt u v with | true => kauruWeightTree.get (pairIdx u v) | false => match Nat.blt v u with | true => kauruWeightTree.get (pairIdx v u) | false => 0",
        "def weightInt (u v : Fin 175) : Nat := weightIntNat u.val v.val",
        "def inANat (v : Nat) : Bool := inCompATree.get v == 1",
        "def inA (v : Fin 175) : Bool := inANat v.val",
        "def sol1ClusterNat (v : Nat) : Nat := sol1ClusterTree.get v % 25",
        "def sol1Cluster (v : Fin 175) : Fin 25 := \xE2\x9F\xA8sol1ClusterNat v.val, Nat.mod_lt _ (by decide)\xE2\x9F\xA9",
        "end KauruData",
    }};

    size_t di = 0;
    for (size_t pi = 0; pi < kPrefixDecls.size(); ++pi) {
        need(di < decls.size(), "INCOMPLETE_LEAN_DATA_DECLS");
        std::string norm = normalize_lean_ws(decls[di]);
        if (pi == 6) {
            need(norm == kPrefixDecls[pi], "MISSING_OR_BAD_LEAN_SCALE");
        } else if (pi == 7) {
            need(norm == kPrefixDecls[pi], "MISSING_OR_BAD_LEAN_THRESH_INT");
        } else {
            need(norm == kPrefixDecls[pi], "BAD_LEAN_SEMANTICS_DECL: prefix " + std::to_string(pi));
        }
        ++di;
    }

    std::unordered_map<std::string, std::shared_ptr<WNode>> empty_env;
    std::unordered_map<std::string, std::shared_ptr<WNode>> blocks;
    for (int blk_idx = 0; blk_idx < 60; ++blk_idx) {
        need(di < decls.size(), "EXPECTED_60_WBLK_DEFS");
        std::string dname, dtype, drhs;
        need(parse_lean_def_header(decls[di], dname, dtype, drhs), "BAD_WBLK_LINE");
        need(dname.rfind("wBlk", 0) == 0 && dtype == "WTree", "EXPECTED_60_WBLK_DEFS");
        std::string idx_s = dname.substr(4);
        need(!idx_s.empty() && idx_s.size() <= 4, "BAD_WBLK_LINE");
        for (char c : idx_s) need(is_ascii_digit(c), "BAD_WBLK_LINE");
        int idx = std::stoi(idx_s);
        need(idx == blk_idx, "OUT_OF_ORDER_WBLK");
        blocks[dname] = parse_wtree_expr(drhs, empty_env);
        ++di;
    }

    need(di < decls.size(), "MISSING_KAURUWEIGHTTREE");
    std::string dname, dtype, drhs;
    need(parse_lean_def_header(decls[di++], dname, dtype, drhs) && dname == "kauruWeightTree" && dtype == "WTree",
         "BAD_KAURUWEIGHTTREE_LINE");
    std::unordered_set<std::string> used_blocks;
    std::shared_ptr<WNode> weight_tree = parse_wtree_expr(drhs, blocks, &used_blocks);
    need(used_blocks.size() == 60, "UNUSED_WBLK_DEF");

    need(di < decls.size(), "MISSING_INCOMPATREE");
    need(parse_lean_def_header(decls[di++], dname, dtype, drhs) && dname == "inCompATree" && dtype == "WTree",
         "BAD_INCOMPATREE_LINE");
    std::shared_ptr<WNode> in_a_tree = parse_wtree_expr(drhs, empty_env);

    need(di < decls.size(), "MISSING_SOL1CLUSTERTREE");
    need(parse_lean_def_header(decls[di++], dname, dtype, drhs) && dname == "sol1ClusterTree" && dtype == "WTree",
         "BAD_SOL1CLUSTERTREE_LINE");
    std::shared_ptr<WNode> sol1_tree = parse_wtree_expr(drhs, empty_env);

    for (size_t si = 0; si < kSuffixDecls.size(); ++si) {
        need(di < decls.size(), "UNEXPECTED_OR_MALFORMED_LEAN_DECL");
        std::string norm = normalize_lean_ws(decls[di]);
        need(norm == kSuffixDecls[si], "UNEXPECTED_OR_MALFORMED_LEAN_DECL: suffix " + std::to_string(si));
        ++di;
    }
    need(di == decls.size(), "UNEXPECTED_OR_MALFORMED_LEAN_DECL: trailing declarations");

    validate_wtree_structure(
        weight_tree, 15225, 1ULL, static_cast<uint64_t>(std::numeric_limits<int64_t>::max()), 20,
        "LEAN_WEIGHTS_MISMATCH_RAW_MPS");
    validate_wtree_structure(in_a_tree, 175, 0ULL, 1ULL, 16, "LEAN_COMPA_MISMATCH_RAW_MPS");
    validate_wtree_structure(sol1_tree, 175, 0ULL, 24ULL, 16, "LEAN_SOL1_MISMATCH_RAW_SOL1");

    weights.clear();
    weights.reserve(15225);
    for (int u = 0; u < 175; ++u) {
        for (int v = u + 1; v < 175; ++v) {
            int64_t k = static_cast<int64_t>(u * 175 - (u * (u + 1)) / 2 + (v - u - 1));
            const BigNat& wv = eval_wtree(weight_tree, k);
            need(wv.is_positive() && wv.fits_i64(), "LEAN_WEIGHTS_MISMATCH_RAW_MPS");
            weights.push_back(wv.to_i64());
        }
    }
    in_a.clear();
    sol1_cl.clear();
    for (int v = 0; v < 175; ++v) {
        const BigNat& av = eval_wtree(in_a_tree, v);
        need(av.cmp_ui_eq(0) || av.cmp_ui_eq(1), "LEAN_COMPA_MISMATCH_RAW_MPS");
        in_a.push_back(av.cmp_ui_eq(1) ? 1 : 0);

        const BigNat& sv = eval_wtree(sol1_tree, v);
        need(sv.cmp_ui_le(24), "LEAN_SOL1_MISMATCH_RAW_SOL1");
        sol1_cl.push_back(static_cast<int>(sv.to_i64()));
    }
}

}  // namespace

int main(int argc, char** argv) {
    try {
        auto t0 = std::chrono::steady_clock::now();
        std::string data_dir, lean_data, pins_path, out_json;
        bool has_pins = false;
        bool allow_unpinned = false;
        for (int i = 1; i < argc; ++i) {
            std::string arg = argv[i];
            if (arg == "--data-dir" && i + 1 < argc) data_dir = argv[++i];
            else if (arg == "--lean-data" && i + 1 < argc) lean_data = argv[++i];
            else if (arg == "--pins" && i + 1 < argc) { pins_path = argv[++i]; has_pins = true; }
            else if (arg == "--out-json" && i + 1 < argc) out_json = argv[++i];
            else if (arg == "--allow-unpinned") allow_unpinned = true;
            else throw VerifyError("UNKNOWN_ARG: " + arg);
        }
        need(!data_dir.empty() && !lean_data.empty(), "MISSING_REQUIRED_ARGS");

        auto pins = load_pins(has_pins, pins_path);
        LoadedFile f_mps = read_and_gunzip_strict(
            data_dir + "/neos-3634244-kauru.mps.gz", pins.at("neos-3634244-kauru.mps.gz"),
            allow_unpinned, "mps", true);
        LoadedFile f_s1 = read_and_gunzip_strict(
            data_dir + "/neos-3634244-kauru.sol1.gz", pins.at("neos-3634244-kauru.sol1.gz"),
            allow_unpinned, "sol1", false);
        LoadedFile f_s2 = read_and_gunzip_strict(
            data_dir + "/neos-3634244-kauru.sol2.gz", pins.at("neos-3634244-kauru.sol2.gz"),
            allow_unpinned, "sol2", false);
        bool any_unpinned = f_mps.unpinned || f_s1.unpinned || f_s2.unpinned;

        // Parse MPS strictly
        const std::vector<std::string> sec_order = {"NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"};
        int sec_idx = -1;
        bool ended = false;
        bool in_int = false;

        std::unordered_map<std::string, int> row_id;
        std::vector<std::string> row_name;
        std::vector<char> row_sense;
        std::vector<std::vector<std::pair<int, Rat>>> row_entries;
        std::vector<bool> has_rhs;
        std::vector<Rat> row_rhs;

        std::unordered_map<std::string, int> col_id;
        std::vector<std::string> col_name;
        std::vector<bool> col_is_int;
        std::unordered_set<int> cur_col_rows;
        int cur_col = -1;

        std::string rhs_label, bnd_label;
        std::map<std::pair<std::string, int>, std::pair<bool, Rat>> bounds;

        const std::string& txt = f_mps.text;
        size_t pos = 0;
        size_t lno = 0;
        while (pos < txt.size()) {
            size_t nl = txt.find('\n', pos);
            if (nl == std::string::npos) nl = txt.size();
            std::string_view line(txt.data() + pos, nl - pos);
            pos = nl + 1;
            ++lno;
            need(!line.empty(), "BLANK_LINE_IN_MPS: line " + std::to_string(lno));
            if (line[0] == '*') continue;
            need(!ended, "TRAILING_AFTER_ENDATA: line " + std::to_string(lno));

            if (line[0] != ' ') {
                auto parts = split_ws(line);
                need(!parts.empty(), "EMPTY_HEADER: line " + std::to_string(lno));
                std::string hdr(parts[0]);
                auto it = std::find(sec_order.begin(), sec_order.end(), hdr);
                need(it != sec_order.end(), "DISALLOWED_SECTION: " + hdr + " at line " + std::to_string(lno));
                int new_idx = static_cast<int>(it - sec_order.begin());
                need(new_idx == sec_idx + 1, "OUT_OF_ORDER_SECTION: " + hdr + " at line " + std::to_string(lno));
                if (sec_idx == 2) {
                    need(!in_int, "UNCLOSED_INTORG_AT_END_OF_COLUMNS: line " + std::to_string(lno));
                }
                sec_idx = new_idx;
                if (hdr == "NAME") {
                    need(parts.size() == 2, "BAD_NAME_LINE: line " + std::to_string(lno));
                } else {
                    need(parts.size() == 1, "EXTRA_TOKENS_ON_SECTION_HEADER: " + hdr);
                }
                if (hdr == "ENDATA") ended = true;
                continue;
            }

            auto parts = split_ws(line);
            need(!parts.empty(), "WHITESPACE_ONLY_LINE: line " + std::to_string(lno));

            if (sec_idx == 1) {  // ROWS
                need(parts.size() == 2 && parts[0].size() == 1, "BAD_ROW_LINE: line " + std::to_string(lno));
                char s = parts[0][0];
                need(s == 'N' || s == 'E' || s == 'L' || s == 'G', "INVALID_ROW_SENSE");
                std::string rn(parts[1]);
                need(row_id.find(rn) == row_id.end(), "DUPLICATE_ROW: " + rn);
                int id = static_cast<int>(row_name.size());
                row_id.emplace(rn, id);
                row_name.push_back(std::move(rn));
                row_sense.push_back(s);
                row_entries.emplace_back();
                has_rhs.push_back(false);
                row_rhs.emplace_back(0);
            } else if (sec_idx == 2) {  // COLUMNS
                if (parts.size() == 3 && parts[1] == "'MARKER'") {
                    if (parts[2] == "'INTORG'") {
                        need(!in_int, "NESTED_INTORG: line " + std::to_string(lno));
                        in_int = true;
                    } else if (parts[2] == "'INTEND'") {
                        need(in_int, "UNMATCHED_INTEND: line " + std::to_string(lno));
                        in_int = false;
                    } else {
                        throw VerifyError("UNKNOWN_MARKER: " + std::string(parts[2]));
                    }
                    cur_col = -1;
                    cur_col_rows.clear();
                    continue;
                }
                need(parts.size() == 3 || parts.size() == 5, "BAD_COLUMNS_LINE: line " + std::to_string(lno));
                std::string cn(parts[0]);
                int cid = -1;
                if (cur_col >= 0 && col_name[static_cast<size_t>(cur_col)] == cn) {
                    cid = cur_col;
                    need(col_is_int[static_cast<size_t>(cid)] == in_int, "MIXED_MARKER_STATE_FOR_COLUMN: " + cn);
                } else {
                    need(col_id.find(cn) == col_id.end(), "NON_CONTIGUOUS_COLUMN: " + cn);
                    cid = static_cast<int>(col_name.size());
                    col_id.emplace(cn, cid);
                    col_name.push_back(std::move(cn));
                    col_is_int.push_back(in_int);
                    cur_col = cid;
                    cur_col_rows.clear();
                }
                for (size_t k = 1; k < parts.size(); k += 2) {
                    std::string rn(parts[k]);
                    auto rit = row_id.find(rn);
                    need(rit != row_id.end(), "UNDECLARED_ROW_IN_COLUMNS: " + rn);
                    int rid = rit->second;
                    need(cur_col_rows.insert(rid).second, "DUPLICATE_COEFF");
                    Rat val = parse_exact_rat(std::string(parts[k + 1]), "COLUMNS:" + std::to_string(lno));
                    row_entries[static_cast<size_t>(rid)].emplace_back(cid, std::move(val));
                }
            } else if (sec_idx == 3) {  // RHS
                need(parts.size() == 3 || parts.size() == 5, "BAD_RHS_LINE: line " + std::to_string(lno));
                std::string rl(parts[0]);
                if (rhs_label.empty()) rhs_label = rl;
                else need(rl == rhs_label, "MULTIPLE_RHS_VECTORS");
                for (size_t k = 1; k < parts.size(); k += 2) {
                    std::string rn(parts[k]);
                    auto rit = row_id.find(rn);
                    need(rit != row_id.end(), "UNDECLARED_ROW_IN_RHS: " + rn);
                    int rid = rit->second;
                    need(row_sense[static_cast<size_t>(rid)] != 'N', "RHS_ON_OBJECTIVE_ROW: " + rn);
                    need(!has_rhs[static_cast<size_t>(rid)], "DUPLICATE_RHS: " + rn);
                    has_rhs[static_cast<size_t>(rid)] = true;
                    row_rhs[static_cast<size_t>(rid)] = parse_exact_rat(std::string(parts[k + 1]), "RHS:" + std::to_string(lno));
                }
            } else if (sec_idx == 4) {  // BOUNDS
                need(parts.size() == 3 || parts.size() == 4, "BAD_BOUNDS_LINE: line " + std::to_string(lno));
                std::string bt(parts[0]), bl(parts[1]), cn(parts[2]);
                static const std::unordered_set<std::string> ok_bt = {"UP", "LO", "FX", "FR", "MI", "PL", "BV", "LI", "UI"};
                need(ok_bt.count(bt) == 1, "UNKNOWN_BOUND_TYPE: " + bt);
                if (bnd_label.empty()) bnd_label = bl;
                else need(bl == bnd_label, "MULTIPLE_BOUND_VECTORS");
                auto cit = col_id.find(cn);
                need(cit != col_id.end(), "UNDECLARED_COL_IN_BOUNDS: " + cn);
                int cid = cit->second;
                auto key = std::make_pair(bt, cid);
                need(bounds.find(key) == bounds.end(), "DUPLICATE_BOUND");
                if (bt == "FR" || bt == "MI" || bt == "PL" || bt == "BV") {
                    need(parts.size() == 3, "UNEXPECTED_BOUND_VAL");
                    bounds.emplace(std::move(key), std::make_pair(false, Rat(0)));
                } else {
                    need(parts.size() == 4, "MISSING_BOUND_VAL");
                    bounds.emplace(std::move(key), std::make_pair(true, parse_exact_rat(std::string(parts[3]), "BOUNDS:" + std::to_string(lno))));
                }
            } else {
                throw VerifyError("DATA_OUTSIDE_SECTION: line " + std::to_string(lno));
            }
        }
        need(ended && sec_idx == 5, "INCOMPLETE_MPS_SECTIONS");

        // 1. Validate dimensions, objective, bounds
        std::vector<int> n_rows, e_rows, l_rows, g_rows;
        for (int r = 0; r < static_cast<int>(row_sense.size()); ++r) {
            if (row_sense[static_cast<size_t>(r)] == 'N') n_rows.push_back(r);
            else if (row_sense[static_cast<size_t>(r)] == 'E') e_rows.push_back(r);
            else if (row_sense[static_cast<size_t>(r)] == 'L') l_rows.push_back(r);
            else if (row_sense[static_cast<size_t>(r)] == 'G') g_rows.push_back(r);
        }
        need(n_rows.size() == 1, "EXPECTED_1_OBJ_ROW");
        need(e_rows.size() == 175, "EXPECTED_175_EQ_ROWS");
        need(l_rows.size() == 761275, "EXPECTED_761275_L_ROWS");
        need(g_rows.empty(), "EXPECTED_0_G_ROWS");
        need(col_name.size() == 4376, "EXPECTED_4376_COLS");

        int t_cid = -1;
        int n_int = 0;
        for (int c = 0; c < static_cast<int>(col_name.size()); ++c) {
            if (col_is_int[static_cast<size_t>(c)]) ++n_int;
            else {
                need(t_cid == -1 && col_name[static_cast<size_t>(c)] == "C0001", "UNEXPECTED_CONT_VARS");
                t_cid = c;
            }
        }
        need(n_int == 4375 && t_cid >= 0, "EXPECTED_4375_INT_VARS");

        const Rat R1(1), Rm1(-1), R7(7), R0(0);
        int obj_rid = n_rows[0];
        need(row_entries[static_cast<size_t>(obj_rid)].size() == 1 &&
             row_entries[static_cast<size_t>(obj_rid)][0].first == t_cid &&
             row_entries[static_cast<size_t>(obj_rid)][0].second == R1,
             "UNEXPECTED_OBJ_ROW");
        need(!has_rhs[static_cast<size_t>(obj_rid)], "OBJ_ROW_HAS_RHS");

        need(bounds.size() == 4375, "EXPECTED_4375_BOUNDS");
        for (int c = 0; c < static_cast<int>(col_name.size()); ++c) {
            if (col_is_int[static_cast<size_t>(c)]) {
                auto it = bounds.find(std::make_pair(std::string("UP"), c));
                need(it != bounds.end() && it->second.first && it->second.second == R1, "BAD_BINARY_BOUND");
            }
        }
        for (const auto& kv : bounds) {
            need(kv.first.second != t_cid, "UNEXPECTED_BOUND_ON_C0001");
        }

        // 2. Structural reduction from row incidence
        std::vector<int> vert(col_name.size(), -1);
        for (int i = 0; i < 175; ++i) {
            int rid = e_rows[static_cast<size_t>(i)];
            need(row_rhs[static_cast<size_t>(rid)] == R1, "BAD_ASSIGN_RHS");
            need(row_entries[static_cast<size_t>(rid)].size() == 25, "BAD_ASSIGN_LEN");
            for (const auto& e : row_entries[static_cast<size_t>(rid)]) {
                need(col_is_int[static_cast<size_t>(e.first)] && e.second == R1, "BAD_ASSIGN_ENTRY");
                need(vert[static_cast<size_t>(e.first)] == -1, "DUPLICATE_VERTEX_ASSIGN");
                vert[static_cast<size_t>(e.first)] = i;
            }
        }

        std::vector<int> cap_rows, pair_rows;
        cap_rows.reserve(25);
        pair_rows.reserve(761250);
        for (int rid : l_rows) {
            bool has_t = false;
            for (const auto& e : row_entries[static_cast<size_t>(rid)]) {
                if (e.first == t_cid) { has_t = true; break; }
            }
            if (has_t) pair_rows.push_back(rid);
            else cap_rows.push_back(rid);
        }
        need(cap_rows.size() == 25, "EXPECTED_25_CAP_ROWS");
        need(pair_rows.size() == 761250, "EXPECTED_761250_PAIR_ROWS");

        std::vector<int> cl(col_name.size(), -1);
        for (int c = 0; c < 25; ++c) {
            int rid = cap_rows[static_cast<size_t>(c)];
            need(row_rhs[static_cast<size_t>(rid)] == R7, "BAD_CAP_RHS");
            need(row_entries[static_cast<size_t>(rid)].size() == 175, "BAD_CAP_LEN");
            for (const auto& e : row_entries[static_cast<size_t>(rid)]) {
                need(col_is_int[static_cast<size_t>(e.first)] && e.second == R1, "BAD_CAP_ENTRY");
                need(cl[static_cast<size_t>(e.first)] == -1, "DUPLICATE_CLUSTER_CAP");
                cl[static_cast<size_t>(e.first)] = c;
            }
        }

        std::vector<bool> pair_vc_seen(175 * 25, false);
        for (int c = 0; c < static_cast<int>(col_name.size()); ++c) {
            if (!col_is_int[static_cast<size_t>(c)]) continue;
            need(vert[static_cast<size_t>(c)] >= 0 && cl[static_cast<size_t>(c)] >= 0, "BIJECTION_DOMAIN_MISMATCH");
            size_t idx = static_cast<size_t>(vert[static_cast<size_t>(c)] * 25 + cl[static_cast<size_t>(c)]);
            need(!pair_vc_seen[idx], "BIJECTION_COLLISION");
            pair_vc_seen[idx] = true;
        }

        auto pidx = [](int u, int v) -> size_t {
            if (u > v) std::swap(u, v);
            return static_cast<size_t>(u * 175 - (u * (u + 1)) / 2 + (v - u - 1));
        };

        std::vector<bool> pair_seen(15225, false);
        std::vector<Rat> D(15225);
        std::vector<int> mult(15225 * 25, 0);

        for (int rid : pair_rows) {
            const auto& ent = row_entries[static_cast<size_t>(rid)];
            need(ent.size() == 3, "BAD_PAIR_ROW_LEN");
            int c1 = -1, c2 = -1;
            Rat a1, a2;
            bool saw_t = false;
            for (const auto& e : ent) {
                if (e.first == t_cid) {
                    need(!saw_t && e.second == Rm1, "BAD_T_COEFF");
                    saw_t = true;
                } else if (c1 == -1) {
                    c1 = e.first; a1 = e.second;
                } else {
                    c2 = e.first; a2 = e.second;
                }
            }
            need(saw_t && c1 >= 0 && c2 >= 0, "BAD_PAIR_ROW_STRUCTURE");
            need(col_is_int[static_cast<size_t>(c1)] && col_is_int[static_cast<size_t>(c2)], "NON_BIN_IN_PAIR_ROW");
            int u = vert[static_cast<size_t>(c1)], v = vert[static_cast<size_t>(c2)];
            int k1 = cl[static_cast<size_t>(c1)], k2 = cl[static_cast<size_t>(c2)];
            need(k1 == k2 && u != v, "BAD_PAIR_INDICES");
            const Rat& rv = row_rhs[static_cast<size_t>(rid)];
            need(a1 == a2 && a1 == rv && a1.sgn() > 0, "ASYMMETRIC_OR_BAD_WEIGHT");
            size_t pi = pidx(u, v);
            if (!pair_seen[pi]) {
                pair_seen[pi] = true;
                D[pi] = a1;
            } else {
                need(D[pi] == a1, "INCONSISTENT_WEIGHT_FOR_PAIR");
            }
            mult[pi * 25 + static_cast<size_t>(k1)] += 1;
        }

        for (size_t i = 0; i < 15225; ++i) need(pair_seen[i], "MISSING_PAIR");
        for (size_t i = 0; i < 15225 * 25; ++i) need(mult[i] == 2, "BAD_PAIR_MULTIPLICITY");

        // Scale to 10^9 integers and record global min/max pair weights
        Rat Rscale(1000000000L, 1UL);
        std::vector<int64_t> scaled_weights(15225);
        int64_t min_w_int = -1, max_w_int = -1;
        std::pair<int, int> min_w_pair{-1, -1}, max_w_pair{-1, -1};
        Rat min_w_rat, max_w_rat;
        for (int u = 0; u < 175; ++u) {
            for (int v = u + 1; v < 175; ++v) {
                size_t i = pidx(u, v);
                Rat sw;
                mpq_mul(sw.q, D[i].q, Rscale.q);
                need(mpz_cmp_ui(mpq_denref(sw.q), 1) == 0 && mpz_sgn(mpq_numref(sw.q)) > 0, "NON_SCALED9_WEIGHT");
                need(mpz_fits_slong_p(mpq_numref(sw.q)) != 0, "WEIGHT_OVERFLOW_INT64");
                int64_t val_int = static_cast<int64_t>(mpz_get_si(mpq_numref(sw.q)));
                scaled_weights[i] = val_int;
                if (min_w_int < 0 || val_int < min_w_int) {
                    min_w_int = val_int;
                    min_w_pair = {u, v};
                    min_w_rat = D[i];
                }
                if (max_w_int < 0 || val_int > max_w_int) {
                    max_w_int = val_int;
                    max_w_pair = {u, v};
                    max_w_rat = D[i];
                }
            }
        }

        // 3. Component split (< 1200) and ALL 48 x 127 = 6,096 A-B pairs
        Rat R1200(1200);
        std::array<int, 175> uf{};
        for (int i = 0; i < 175; ++i) uf[static_cast<size_t>(i)] = i;
        auto find_uf = [&](int x) {
            while (uf[static_cast<size_t>(x)] != x) {
                uf[static_cast<size_t>(x)] = uf[static_cast<size_t>(uf[static_cast<size_t>(x)])];
                x = uf[static_cast<size_t>(x)];
            }
            return x;
        };
        for (int u = 0; u < 175; ++u) {
            for (int v = u + 1; v < 175; ++v) {
                if (D[pidx(u, v)] < R1200) {
                    uf[static_cast<size_t>(find_uf(u))] = find_uf(v);
                }
            }
        }
        std::map<int, std::vector<int>> comp_map;
        for (int i = 0; i < 175; ++i) comp_map[find_uf(i)].push_back(i);
        std::vector<std::vector<int>> comps;
        for (auto& kv : comp_map) comps.push_back(std::move(kv.second));
        std::sort(comps.begin(), comps.end(), [](const auto& a, const auto& b) { return a.size() < b.size(); });
        need(comps.size() == 2 && comps[0].size() == 48 && comps[1].size() == 127, "UNEXPECTED_COMPONENT_SPLIT");

        std::array<bool, 175> inA{};
        for (int v : comps[0]) inA[static_cast<size_t>(v)] = true;
        need(comps[0].size() % 7 == 6, "MOD7_PRECONDITION_FAILED");

        Rat T_opt;
        mpq_set_si(T_opt.q, 13980156859L, 10000000UL);
        mpq_canonicalize(T_opt.q);

        int cross_checked = 0, cross_gt = 0;
        std::vector<std::tuple<Rat, int, int>> cross_lt, cross_eq;
        for (int a : comps[0]) {
            for (int b : comps[1]) {
                const Rat& w = D[pidx(a, b)];
                ++cross_checked;
                if (w < T_opt) cross_lt.emplace_back(w, a, b);
                else if (w == T_opt) cross_eq.emplace_back(w, a, b);
                else ++cross_gt;
            }
        }
        need(cross_checked == 6096, "CROSS_COUNT_MISMATCH");
        need(cross_lt.size() == 24, "EXPECTED_24_CROSS_EDGES_LT_T");
        need(cross_eq.size() == 1 && std::get<1>(cross_eq[0]) == 11 && std::get<2>(cross_eq[0]) == 18, "UNEXPECTED_EQ_EDGE");
        need(cross_gt == 6071, "EXPECTED_6071_CROSS_EDGES_GT_T");

        std::set<int> act_a_set, act_b_set;
        for (const auto& t : cross_lt) {
            act_a_set.insert(std::get<1>(t));
            act_b_set.insert(std::get<2>(t));
        }
        std::vector<int> act_a(act_a_set.begin(), act_a_set.end());
        std::vector<int> act_b(act_b_set.begin(), act_b_set.end());
        need(act_a == std::vector<int>({11, 56, 60, 61, 62, 63}), "UNEXPECTED_ACT_A");
        need(act_b == std::vector<int>({16, 18, 20, 24, 36, 37, 40, 42}), "UNEXPECTED_ACT_B");
        std::vector<int> act_all = act_a;
        act_all.insert(act_all.end(), act_b.begin(), act_b.end());
        std::sort(act_all.begin(), act_all.end());

        // 4. Dual independent crossing 7-clique enumeration (< T_opt)
        // Method 1: all C(14,7) = 3,432 7-subsets of active vertices
        std::set<std::array<int, 7>> cliques_14;
        int subsets_checked = 0;
        for (int i0 = 0; i0 < 14; ++i0)
        for (int i1 = i0 + 1; i1 < 14; ++i1)
        for (int i2 = i1 + 1; i2 < 14; ++i2)
        for (int i3 = i2 + 1; i3 < 14; ++i3)
        for (int i4 = i3 + 1; i4 < 14; ++i4)
        for (int i5 = i4 + 1; i5 < 14; ++i5)
        for (int i6 = i5 + 1; i6 < 14; ++i6) {
            ++subsets_checked;
            std::array<int, 7> S = {act_all[i0], act_all[i1], act_all[i2], act_all[i3],
                                    act_all[i4], act_all[i5], act_all[i6]};
            int ca = 0;
            for (int v : S) if (inA[static_cast<size_t>(v)]) ++ca;
            if (ca == 0 || ca == 7) continue;
            bool ok = true;
            for (int x = 0; x < 7 && ok; ++x)
                for (int y = x + 1; y < 7 && ok; ++y)
                    if (!(D[pidx(S[x], S[y])] < T_opt)) ok = false;
            if (ok) cliques_14.insert(S);
        }
        need(subsets_checked == 3432, "BAD_SUBSET_COUNT");

        // Method 2: full 175-vertex clique growth starting from each crossing edge < T_opt
        std::array<std::array<bool, 175>, 175> adj{};
        for (int u = 0; u < 175; ++u) {
            for (int v = u + 1; v < 175; ++v) {
                if (D[pidx(u, v)] < T_opt) {
                    adj[static_cast<size_t>(u)][static_cast<size_t>(v)] = true;
                    adj[static_cast<size_t>(v)][static_cast<size_t>(u)] = true;
                }
            }
        }
        std::set<std::array<int, 7>> cliques_175;
        auto grow = [&](auto&& self, std::vector<int>& cur, const std::vector<int>& cand) -> void {
            if (cur.size() == 7) {
                std::array<int, 7> arr{};
                for (size_t i = 0; i < 7; ++i) arr[i] = cur[i];
                std::sort(arr.begin(), arr.end());
                cliques_175.insert(arr);
                return;
            }
            size_t need_k = 7 - cur.size();
            for (size_t i = 0; i < cand.size(); ++i) {
                if (cand.size() - i < need_k) break;
                int v = cand[i];
                std::vector<int> nxt;
                for (size_t j = i + 1; j < cand.size(); ++j) {
                    if (adj[static_cast<size_t>(v)][static_cast<size_t>(cand[j])]) nxt.push_back(cand[j]);
                }
                cur.push_back(v);
                self(self, cur, nxt);
                cur.pop_back();
            }
        };
        for (const auto& t : cross_lt) {
            int a = std::get<1>(t), b = std::get<2>(t);
            std::vector<int> cur = {a, b}, cand;
            for (int v = 0; v < 175; ++v) {
                if (v != a && v != b && adj[static_cast<size_t>(a)][static_cast<size_t>(v)] &&
                    adj[static_cast<size_t>(b)][static_cast<size_t>(v)]) {
                    cand.push_back(v);
                }
            }
            grow(grow, cur, cand);
        }
        need(cliques_14 == cliques_175, "CLIQUE_ENUM_MISMATCH");
        need(cliques_14.size() == 3, "EXPECTED_3_CROSSING_7CLIQUES");
        std::vector<int> a_sizes;
        for (const auto& K : cliques_14) {
            int ca = 0;
            bool has60 = false;
            for (int v : K) {
                if (inA[static_cast<size_t>(v)]) ++ca;
                if (v == 60) has60 = true;
            }
            need(has60, "VERTEX_60_NOT_IN_ALL_CLIQUES");
            a_sizes.push_back(ca);
        }
        std::sort(a_sizes.begin(), a_sizes.end());
        need(a_sizes == std::vector<int>({2, 3, 5}), "UNEXPECTED_CLIQUE_A_SIZES");

        // 5. Audit Official Sol 1, Official Sol 2, and the 11<->54 swap witness in exact GMP mpq_t
        auto parse_sol_vec = [&](const std::string& stxt, const std::string& label) -> std::vector<Rat> {
            std::vector<Rat> x(col_name.size(), Rat(0));
            std::vector<bool> seen(col_name.size(), false);
            size_t p = 0, ln = 0;
            while (p < stxt.size()) {
                size_t nl = stxt.find('\n', p);
                if (nl == std::string::npos) nl = stxt.size();
                std::string_view line(stxt.data() + p, nl - p);
                p = nl + 1;
                ++ln;
                auto parts = split_ws(line);
                if (parts.empty()) continue;
                if (parts[0][0] == '#') continue;
                if (parts[0] == "=obj=") {
                    need(parts.size() == 2, "BAD_SOL_LINE(" + label + "): line " + std::to_string(ln));
                    (void)parse_exact_rat(std::string(parts[1]), label + ":" + std::to_string(ln));
                    continue;
                }
                need(parts.size() == 2, "BAD_SOL_LINE(" + label + "): line " + std::to_string(ln));
                std::string cn(parts[0]);
                auto cit = col_id.find(cn);
                need(cit != col_id.end(), "UNKNOWN_SOL_COL(" + label + "): " + cn);
                int cid = cit->second;
                need(!seen[static_cast<size_t>(cid)], "DUPLICATE_SOL_COL(" + label + "): " + cn);
                seen[static_cast<size_t>(cid)] = true;
                x[static_cast<size_t>(cid)] = parse_exact_rat(std::string(parts[1]), label + ":" + std::to_string(ln));
            }
            return x;
        };

        auto audit_sol_vec = [&](const std::vector<Rat>& x, const std::string& label) -> SolAudit {
            SolAudit sa;
            sa.objective = x[static_cast<size_t>(t_cid)];
            mpq_t lhs, term, diff, viol;
            mpq_init(lhs); mpq_init(term); mpq_init(diff); mpq_init(viol);
            for (size_t r = 0; r < row_sense.size(); ++r) {
                char s = row_sense[r];
                if (s == 'N') continue;
                mpq_set_ui(lhs, 0, 1);
                bool has_t = false;
                for (const auto& e : row_entries[r]) {
                    if (e.first == t_cid) has_t = true;
                    const Rat& xv = x[static_cast<size_t>(e.first)];
                    if (xv.sgn() != 0) {
                        mpq_mul(term, e.second.q, xv.q);
                        mpq_add(lhs, lhs, term);
                    }
                }
                mpq_sub(diff, lhs, row_rhs[r].q);
                if (s == 'E') mpq_abs(viol, diff);
                else if (s == 'L') mpq_set(viol, diff);
                else mpq_neg(viol, diff);
                if (mpq_cmp(viol, sa.max_row_viol.q) > 0) mpq_set(sa.max_row_viol.q, viol);
                if (s == 'L' && has_t && mpq_sgn(viol) == 0) ++sa.tight_pair_rows;
            }
            mpq_clear(lhs); mpq_clear(term); mpq_clear(diff); mpq_clear(viol);

            Rat Rhalf(1, 2);
            std::array<std::vector<int>, 25> clusters;
            sa.v_cluster.fill(-1);
            for (size_t c = 0; c < col_name.size(); ++c) {
                if (!col_is_int[c]) continue;
                const Rat& xv = x[c];
                if (xv == R1) {
                    ++sa.exact_ones;
                    clusters[static_cast<size_t>(cl[c])].push_back(vert[c]);
                    sa.v_cluster[static_cast<size_t>(vert[c])] = cl[c];
                } else if (xv != R0) {
                    need(xv >= R0 && xv <= R1, "OUT_OF_BOUNDS_BINARY(" + label + ")");
                    ++sa.num_non_binary;
                    Rat one_minus;
                    mpq_sub(one_minus.q, R1.q, xv.q);
                    const Rat& iv = (xv < one_minus) ? xv : one_minus;
                    if (iv > sa.max_int_viol) sa.max_int_viol = iv;
                    if (xv > Rhalf) {
                        clusters[static_cast<size_t>(cl[c])].push_back(vert[c]);
                        sa.v_cluster[static_cast<size_t>(vert[c])] = cl[c];
                    }
                }
            }
            sa.rounded_sizes_ok = true;
            for (int k = 0; k < 25; ++k) {
                if (clusters[static_cast<size_t>(k)].size() != 7) sa.rounded_sizes_ok = false;
            }
            if (sa.rounded_sizes_ok) {
                for (int k = 0; k < 25; ++k) {
                    const auto& vs = clusters[static_cast<size_t>(k)];
                    for (size_t i = 0; i < vs.size(); ++i) {
                        for (size_t j = i + 1; j < vs.size(); ++j) {
                            const Rat& d = D[pidx(vs[i], vs[j])];
                            if (d > sa.rounded_diam) sa.rounded_diam = d;
                        }
                    }
                }
            }
            return sa;
        };

        std::vector<Rat> x_s1 = parse_sol_vec(f_s1.text, "sol1");
        std::vector<Rat> x_s2 = parse_sol_vec(f_s2.text, "sol2");
        SolAudit s1 = audit_sol_vec(x_s1, "sol1");
        SolAudit s2 = audit_sol_vec(x_s2, "sol2");

        need(s1.objective == T_opt, "SOL1_OBJ_MISMATCH");
        need(s1.max_row_viol == R0, "SOL1_ROW_VIOLATION");
        need(s1.num_non_binary == 0, "SOL1_FRACTIONAL_BINARIES");
        need(s1.exact_ones == 175, "SOL1_ONES_MISMATCH");
        need(s1.tight_pair_rows == 2, "SOL1_TIGHT_ROWS_MISMATCH");
        need(s1.rounded_sizes_ok && s1.rounded_diam == T_opt, "SOL1_CLUSTER_AUDIT_FAILED");

        Rat s2_expected = parse_exact_rat("1398.014670518538", "s2_expected");
        need(s2.objective == s2_expected, "SOL2_OBJ_MISMATCH");
        need(s2.num_non_binary == 6, "SOL2_NONBIN_MISMATCH");
        need(s2.rounded_sizes_ok && s2.rounded_diam == T_opt, "SOL2_ROUNDED_DIAM_MISMATCH");

        // Exact absolute-1e-6 slack formula matching BermudaScope v38 CSV (13 decimals)
        Rat bermuda, factor(999998L, 1000000UL), row_tol(1L, 1000000UL);
        mpq_mul(bermuda.q, T_opt.q, factor.q);
        mpq_sub(bermuda.q, bermuda.q, row_tol.q);
        Rat bermuda_pub = parse_exact_rat("1398.0128888686282", "bermuda_pub");
        need(bermuda == bermuda_pub, "BERMUDA_FORMULA_MISMATCH");

        // 5b. Forced crossing-cluster threshold U, second-largest Sol 1 pair, and exact 11<->54 swap audit
        Rat U_forced(14263081154LL, 10000000UL);
        need(D[pidx(18, 54)] == U_forced, "U_FORCED_WEIGHT_MISMATCH");
        size_t cross_lt_U_cnt = 0, cross_eq_U_cnt = 0;
        std::set<int> f_act_a_set, f_v62_b_set, f_v11_b_set;
        int eq_u_a = -1, eq_u_b = -1;
        for (int a : comps[0]) {
            for (int b : comps[1]) {
                const Rat& w = D[pidx(a, b)];
                if (w < U_forced) {
                    ++cross_lt_U_cnt;
                    f_act_a_set.insert(a);
                    if (a == 62) f_v62_b_set.insert(b);
                    if (a == 11) f_v11_b_set.insert(b);
                } else if (w == U_forced) {
                    ++cross_eq_U_cnt;
                    eq_u_a = a; eq_u_b = b;
                }
            }
        }
        std::vector<int> forced_act_a(f_act_a_set.begin(), f_act_a_set.end());
        std::vector<int> forced_v62_b(f_v62_b_set.begin(), f_v62_b_set.end());
        std::vector<int> forced_v11_b(f_v11_b_set.begin(), f_v11_b_set.end());
        need(cross_lt_U_cnt == 30, "UNEXPECTED_CROSS_LT_U");
        need(cross_eq_U_cnt == 1 && eq_u_a == 54 && eq_u_b == 18, "UNEXPECTED_CROSS_EQ_U");
        need(forced_act_a == std::vector<int>({11, 56, 60, 61, 62, 63}), "UNEXPECTED_FORCED_ACT_A");
        need(forced_v62_b == std::vector<int>({18, 20}), "UNEXPECTED_FORCED_V62_B");
        need(forced_v11_b == std::vector<int>({18, 24, 36, 37, 40, 42}), "UNEXPECTED_FORCED_V11_B");
        std::vector<int> forced_cluster = forced_act_a;
        forced_cluster.push_back(18);
        std::sort(forced_cluster.begin(), forced_cluster.end());
        need(forced_cluster == std::vector<int>({11, 18, 56, 60, 61, 62, 63}), "BAD_FORCED_CLUSTER");
        Rat u_minus_t;
        mpq_sub(u_minus_t.q, U_forced.q, T_opt.q);
        int64_t u_int = scaled_weights[pidx(18, 54)];
        int64_t t_int = scaled_weights[pidx(11, 18)];
        int64_t inc_int = u_int - t_int;
        __int128 pct_num = static_cast<__int128>(2) * 100 * inc_int * 1000000 + t_int;
        __int128 pct_den = static_cast<__int128>(2) * t_int;
        int64_t pct_scaled6 = static_cast<int64_t>(pct_num / pct_den);
        std::ostringstream pct_oss;
        pct_oss << (pct_scaled6 / 1000000) << "." << std::setw(6) << std::setfill('0') << (pct_scaled6 % 1000000) << "%";
        std::string inc_pct_str = pct_oss.str();
        need(inc_pct_str == "2.023756%", "UNEXPECTED_U_INC_PCT");

        // Exact second-largest within-cluster pair in Official Solution 1
        Rat sol1_second_max(-1L, 1UL);
        std::pair<int, int> sol1_second_pair(-1, -1);
        for (int u = 0; u < 175; ++u) {
            for (int v = u + 1; v < 175; ++v) {
                if (s1.v_cluster[static_cast<size_t>(u)] != s1.v_cluster[static_cast<size_t>(v)]) continue;
                if (u == 11 && v == 18) continue;
                const Rat& d = D[pidx(u, v)];
                if (d > sol1_second_max) {
                    sol1_second_max = d;
                    sol1_second_pair = {u, v};
                }
            }
        }
        Rat sol1_second_exp(13925761687LL, 10000000UL);
        need(sol1_second_max == sol1_second_exp, "SOL1_SECOND_MAX_MISMATCH");
        need(sol1_second_pair == std::make_pair(1, 146), "SOL1_SECOND_MAX_PAIR_MISMATCH");
        int64_t s2_max_int = scaled_weights[pidx(sol1_second_pair.first, sol1_second_pair.second)];

        // Exact raw-MPS 761,450-row audit of the 11 <-> 54 swapped Official Solution 1
        std::array<int, 25> cid11, cid54;
        cid11.fill(-1); cid54.fill(-1);
        for (size_t c = 0; c < col_name.size(); ++c) {
            if (!col_is_int[c]) continue;
            if (vert[c] == 11) cid11[static_cast<size_t>(cl[c])] = static_cast<int>(c);
            else if (vert[c] == 54) cid54[static_cast<size_t>(cl[c])] = static_cast<int>(c);
        }
        std::vector<Rat> x_swap = x_s1;
        x_swap[static_cast<size_t>(t_cid)] = U_forced;
        for (int k = 0; k < 25; ++k) {
            int i11 = cid11[static_cast<size_t>(k)], i54 = cid54[static_cast<size_t>(k)];
            need(i11 >= 0 && i54 >= 0, "MISSING_SWAP_COLS");
            x_swap[static_cast<size_t>(i11)] = x_s1[static_cast<size_t>(i54)];
            x_swap[static_cast<size_t>(i54)] = x_s1[static_cast<size_t>(i11)];
        }
        SolAudit s_swap = audit_sol_vec(x_swap, "swap_11_54");
        need(s_swap.objective == U_forced, "SWAP_OBJ_MISMATCH");
        need(s_swap.max_row_viol == R0, "SWAP_ROW_VIOLATION");
        need(s_swap.num_non_binary == 0, "SWAP_FRACTIONAL_BINARIES");
        need(s_swap.exact_ones == 175, "SWAP_ONES_MISMATCH");
        need(s_swap.tight_pair_rows == 2, "SWAP_TIGHT_ROWS_MISMATCH");
        need(s_swap.rounded_sizes_ok && s_swap.rounded_diam == U_forced, "SWAP_CLUSTER_AUDIT_FAILED");
        bool swap_separates = (s_swap.v_cluster[11] != s_swap.v_cluster[18]);
        need(swap_separates, "SWAP_DOES_NOT_SEPARATE_11_18");
        std::pair<int, int> swap_bottleneck(-1, -1);
        for (int u = 0; u < 175; ++u) {
            for (int v = u + 1; v < 175; ++v) {
                if (s_swap.v_cluster[static_cast<size_t>(u)] != s_swap.v_cluster[static_cast<size_t>(v)]) continue;
                if (D[pidx(u, v)] == U_forced) {
                    need(swap_bottleneck.first == -1, "SWAP_MULTIPLE_BOTTLENECKS");
                    swap_bottleneck = {u, v};
                }
            }
        }
        need(swap_bottleneck == std::make_pair(18, 54), "SWAP_BOTTLENECK_MISMATCH");

        // 6. Cross-verify lean/KauruData.lean against parsed raw MPS + Sol 1
        std::vector<int64_t> lean_w;
        std::vector<int> lean_ina, lean_sol1;
        parse_lean_data(lean_data, lean_w, lean_ina, lean_sol1);
        bool lean_matched = (lean_w == scaled_weights);
        need(lean_matched, "LEAN_WEIGHTS_MISMATCH_RAW_MPS");
        for (int v = 0; v < 175; ++v) {
            need(lean_ina[static_cast<size_t>(v)] == (inA[static_cast<size_t>(v)] ? 1 : 0), "LEAN_COMPA_MISMATCH_RAW_MPS");
            need(lean_sol1[static_cast<size_t>(v)] == s1.v_cluster[static_cast<size_t>(v)], "LEAN_SOL1_MISMATCH_RAW_SOL1");
        }

        size_t pairs_unique_cnt = static_cast<size_t>(std::count(pair_seen.begin(), pair_seen.end(), true));
        size_t rows_total_constraints_cnt = e_rows.size() + l_rows.size() + g_rows.size();

        // Compute canonical weights SHA-256
        std::ostringstream woss;
        for (int64_t w : scaled_weights) woss << w << '\n';
        std::string wbuf = woss.str();
        std::string w_sha = sha256_hex(reinterpret_cast<const uint8_t*>(wbuf.data()), wbuf.size());

        auto t1 = std::chrono::steady_clock::now();
        double elapsed = std::chrono::duration<double>(t1 - t0).count();

        Rat min_cr = std::get<0>(cross_lt[0]), max_cr = std::get<0>(cross_lt[0]);
        for (const auto& t : cross_lt) {
            if (std::get<0>(t) < min_cr) min_cr = std::get<0>(t);
            if (std::get<0>(t) > max_cr) max_cr = std::get<0>(t);
        }

        std::vector<std::tuple<Rat, int, int>> cross_le = cross_lt;
        cross_le.insert(cross_le.end(), cross_eq.begin(), cross_eq.end());
        std::sort(cross_le.begin(), cross_le.end(), [](const auto& x, const auto& y) {
            if (std::get<0>(x) < std::get<0>(y)) return true;
            if (std::get<0>(y) < std::get<0>(x)) return false;
            if (std::get<1>(x) != std::get<1>(y)) return std::get<1>(x) < std::get<1>(y);
            return std::get<2>(x) < std::get<2>(y);
        });

        auto emit_int_vec = [](std::ostringstream& os, const std::vector<int>& vec) {
            os << "[";
            for (size_t i = 0; i < vec.size(); ++i) {
                if (i > 0) os << ",";
                os << vec[i];
            }
            os << "]";
        };

#ifndef KAURU_VERIFIER_TAG
#define KAURU_VERIFIER_TAG "A_cpp_gmp_exact_Q"
#endif

        std::ostringstream j;
        j << "{";
        j << "\"active_A\":"; emit_int_vec(j, act_a); j << ",";
        j << "\"active_B\":"; emit_int_vec(j, act_b); j << ",";
        j << "\"bermuda_formula_exact\":\"" << bermuda.to_string() << "\",";
        j << "\"cols_binary\":" << n_int << ",\"cols_total\":" << col_name.size()
          << ",\"comp_A\":" << comps[0].size() << ",\"comp_B\":" << comps[1].size() << ",";
        j << "\"cross_edges_eq_T\":" << cross_eq.size() << ",\"cross_edges_gt_T\":" << cross_gt
          << ",\"cross_edges_lt_T\":" << cross_lt.size() << ",\"cross_pairs_checked\":" << cross_checked << ",";
        j << "\"crossing_7cliques\":[";
        bool first_k = true;
        for (const auto& K : cliques_14) {
            if (!first_k) j << ",";
            first_k = false;
            j << "[";
            for (size_t i = 0; i < 7; ++i) {
                if (i > 0) j << ",";
                j << K[i];
            }
            j << "]";
        }
        j << "],";
        j << "\"crossing_7cliques_A_sizes\":"; emit_int_vec(j, a_sizes);
        j << ",\"crossing_7cliques_count\":" << cliques_14.size() << ",";
        j << "\"crossing_edges\":[";
        for (size_t idx = 0; idx < cross_le.size(); ++idx) {
            if (idx > 0) j << ",";
            const auto& tup = cross_le[idx];
            int a = std::get<1>(tup), b = std::get<2>(tup);
            const Rat& w = std::get<0>(tup);
            int64_t sw_int = scaled_weights[pidx(a, b)];
            const char* rel = (w < T_opt) ? "lt_opt" : "eq_opt";
            j << "[" << (idx + 1) << "," << a << "," << b << ",\"" << w.to_string()
              << "\",\"" << format_scaled9(sw_int, 7) << "\",\"" << rel << "\"]";
        }
        j << "],";
        j << "\"elapsed_s\":" << std::fixed << std::setprecision(3) << elapsed << ",";
        j << "\"forced_active_A_lt_U\":"; emit_int_vec(j, forced_act_a); j << ",";
        j << "\"forced_cluster\":"; emit_int_vec(j, forced_cluster); j << ",";
        j << "\"forced_cross_edges_eq_U\":" << cross_eq_U_cnt << ",\"forced_cross_edges_lt_U\":" << cross_lt_U_cnt << ",";
        j << "\"forced_threshold_decimal\":\"" << format_scaled9(u_int, 7) << "\",";
        j << "\"forced_threshold_exact\":\"" << U_forced.to_string() << "\",";
        j << "\"forced_threshold_increase_decimal\":\"" << format_scaled9(inc_int, 7) << "\",";
        j << "\"forced_threshold_increase_exact\":\"" << u_minus_t.to_string() << "\",";
        j << "\"forced_threshold_increase_pct\":\"" << inc_pct_str << "\",";
        j << "\"forced_v11_B_lt_U\":"; emit_int_vec(j, forced_v11_b); j << ",";
        j << "\"forced_v62_B_lt_U\":"; emit_int_vec(j, forced_v62_b); j << ",";
        j << "\"lean_data_matched\":" << (lean_matched ? "true" : "false") << ",";
        j << "\"max_cross_lt_T_weight\":\"" << max_cr.to_string() << "\",";
        j << "\"max_weight_decimal\":\"" << format_scaled9(max_w_int, 9) << "\",";
        j << "\"max_weight_exact\":\"" << max_w_rat.to_string() << "\",";
        j << "\"max_weight_pair\":[" << max_w_pair.first << "," << max_w_pair.second << "],";
        j << "\"min_cross_weight\":\"" << min_cr.to_string() << "\",";
        j << "\"min_weight_decimal\":\"" << format_scaled9(min_w_int, 9) << "\",";
        j << "\"min_weight_exact\":\"" << min_w_rat.to_string() << "\",";
        j << "\"min_weight_pair\":[" << min_w_pair.first << "," << min_w_pair.second << "],";
        j << "\"mps_sha256\":\"" << f_mps.sha256 << "\",";
        j << "\"opt_exact\":\"" << T_opt.to_string() << "\",";
        j << "\"pairs_unique\":" << pairs_unique_cnt << ",\"rows_cap\":" << cap_rows.size()
          << ",\"rows_eq\":" << e_rows.size() << ",\"rows_pair\":" << pair_rows.size()
          << ",\"rows_total_constraints\":" << rows_total_constraints_cnt << ",";
        j << "\"sol1_max_row_viol\":\"" << s1.max_row_viol.to_string_compact()
          << "\",\"sol1_non_binary\":" << s1.num_non_binary << ",\"sol1_obj_exact\":\"" << s1.objective.to_string() << "\",";
        j << "\"sol1_second_max_decimal\":\"" << format_scaled9(s2_max_int, 7) << "\","
          << "\"sol1_second_max_exact\":\"" << sol1_second_max.to_string() << "\","
          << "\"sol1_second_max_pair\":[" << sol1_second_pair.first << "," << sol1_second_pair.second << "],"
          << "\"sol1_sha256\":\"" << f_s1.sha256 << "\",\"sol1_tight_pair_rows\":" << s1.tight_pair_rows << ",";
        j << "\"sol2_max_int_viol\":\"" << std::scientific << std::setprecision(12) << s2.max_int_viol.to_double() << "\",";
        j << "\"sol2_max_row_viol\":\"" << std::scientific << std::setprecision(12) << s2.max_row_viol.to_double() << "\",";
        j << "\"sol2_non_binary\":" << s2.num_non_binary << ",\"sol2_obj_exact\":\"" << s2.objective.to_string() << "\",";
        j << "\"sol2_rounded_diam_exact\":\"" << s2.rounded_diam.to_string() << "\",";
        j << "\"sol2_sha256\":\"" << f_s2.sha256 << "\",";
        j << "\"status\":\"" << (any_unpinned ? "DIAGNOSTIC_UNPINNED" : "PASS") << "\",";
        j << "\"swap_11_54_bottleneck_pair\":[" << swap_bottleneck.first << "," << swap_bottleneck.second << "],"
          << "\"swap_11_54_max_row_viol\":\"" << s_swap.max_row_viol.to_string_compact() << "\","
          << "\"swap_11_54_non_binary\":" << s_swap.num_non_binary << ","
          << "\"swap_11_54_obj_exact\":\"" << s_swap.objective.to_string() << "\","
          << "\"swap_11_54_separates_11_18\":" << (swap_separates ? "true" : "false") << ","
          << "\"swap_11_54_tight_pair_rows\":" << s_swap.tight_pair_rows << ",";
        j << "\"unpinned\":" << (any_unpinned ? "true" : "false") << ",";
        j << "\"verifier\":\"" << KAURU_VERIFIER_TAG << "\",";
        j << "\"weights_sha256\":\"" << w_sha << "\"";
        j << "}";
        std::string js = j.str();
        if (!out_json.empty()) {
            std::ofstream of(out_json);
            need(static_cast<bool>(of), "CANNOT_WRITE_OUT_JSON");
            of << js << "\n";
        }
        std::cout << js << "\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "FAIL: " << e.what() << "\n";
        return 1;
    }
}
