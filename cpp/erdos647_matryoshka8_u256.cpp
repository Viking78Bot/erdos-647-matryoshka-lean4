// erdos647_matryoshka8_u256.cpp — 8-Ring 256-Bit (220+ Bit) Matryoshka Engine for Erdős Problem #647 (£25)
//
// Author: Dmitriy Shultsev (2026-12-07)
//
// Mathematical 8-Ring Matryoshka Completeness Theorem (0 false negatives for all n > 10^12):
//   Every solution n > 12,312 to Erdős #647 satisfies n = 360,360 * k, and for ALL EIGHT shifts:
//     r ∈ {2, 4, 6, 10, 12, 18, 20, 24},
//   the cofactor u_r = (360,360 / r) * k - 1 cannot be divisible by ANY prime p with 17 <= p <= 65,536:
//     - r ∈ {2, 4, 6, 12}: gcd(r, u_r) = 1 and tau(n - r) <= r + 2 forces tau(u_r) <= 2 (u_r strictly prime).
//     - r ∈ {10, 18, 20}: either gcd(r, u_r) = 1 => tau(u_r) <= 3 (prime or prime-square > p^2),
//       or q ∈ {3, 5} divides u_r => enhanced valuation forces the prime-cofactor w to satisfy tau(w) <= 2
//       with bounded q-power <= 5^6, impossible for n > 10^12 if p | w.
//     - r = 24: if k is even, gcd(24, u_24) = 1 => tau(u_24) <= 3 (prime or prime-square > p^2);
//       if k is odd, 48 | (n - 24) => 2*(a + 1)*tau(w) <= 26 (a >= 4) => tau(w) <= 2 and a <= 12,
//       impossible for n > 10^12 if p | w.
//
// Hardware & Precision Architecture:
//   - Pre-folded (17 * 19 * 23 = 7,429)-word 64-bit bitmask pattern (`memcpy` L1/L2 initialization)
//     + 8-offset L2-resident segmented bit-sieve (BLOCK_K = 2^22 = 4,194,304 -> 1.51146e12 n-range/block).
//   - Exact 3-Tier Register Dispatch:
//       * Tier 1 (< 2^64): hardware u64/u128 + deterministic 7-base Sinclaire Miller-Rabin.
//       * Tier 2 (2^64 .. 2^81, covering full Layer 66 = 2^66 = 7.3787e19): native u128 + deterministic
//         12-base Sorenson-Webster Miller-Rabin (100% deterministic up to 3.317e24 > 2^81).
//       * Tier 3 (up to 2^256, covering 220-bit Dyadic Altitude Probes 2^70 .. 2^220): full 4-limb U256
//         256-bit arithmetic + 256-bit Miller-Rabin & 8-ring altitude audit!

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

using u64 = uint64_t;
using u128 = __uint128_t;

static constexpr u64 STEP_N = 360360ULL;
static constexpr u64 BLOCK_K = (1ULL << 22);       // 4,194,304 k-values = 1.51146e12 n per block
static constexpr u64 BLOCK_WORDS = BLOCK_K >> 6;   // 65,536 words = 512 KiB (fits in 1 MiB L2/core)
static constexpr u64 FOLD_PERIOD = 17ULL * 19ULL * 23ULL; // 7,429 words (gcd(64, 7429) == 1)

// ==================== FULL 256-BIT UNSIGNED INTEGER (SUPPORTS 220+ BITS) ====================
struct U256 {
    u64 w[4]; // little-endian limbs: value = w[0] + w[1]*2^64 + w[2]*2^128 + w[3]*2^192

    static U256 from_u64(u64 x) { return {{x, 0, 0, 0}}; }
    static U256 from_u128(u128 x) { return {{static_cast<u64>(x), static_cast<u64>(x >> 64), 0, 0}}; }
    static U256 pow2(int bit) {
        U256 r{{0, 0, 0, 0}};
        if (bit >= 0 && bit < 256) r.w[bit >> 6] = (1ULL << (bit & 63));
        return r;
    }
    bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    bool is_odd() const { return (w[0] & 1ULL) != 0; }
};

static inline int cmp_u256(const U256& a, const U256& b) {
    for (int i = 3; i >= 0; --i) {
        if (a.w[i] != b.w[i]) return (a.w[i] < b.w[i]) ? -1 : 1;
    }
    return 0;
}

static inline U256 add_u256(const U256& a, const U256& b, u64* carry_out = nullptr) {
    U256 r;
    u128 c = 0;
    for (int i = 0; i < 4; ++i) {
        u128 s = static_cast<u128>(a.w[i]) + b.w[i] + c;
        r.w[i] = static_cast<u64>(s);
        c = s >> 64;
    }
    if (carry_out) *carry_out = static_cast<u64>(c);
    return r;
}

static inline U256 sub_u256(const U256& a, const U256& b) {
    U256 r;
    u128 borrow = 0;
    for (int i = 0; i < 4; ++i) {
        u128 bi = static_cast<u128>(b.w[i]) + borrow;
        if (a.w[i] >= bi) {
            r.w[i] = a.w[i] - static_cast<u64>(bi);
            borrow = 0;
        } else {
            r.w[i] = static_cast<u64>((static_cast<u128>(1) << 64) + a.w[i] - bi);
            borrow = 1;
        }
    }
    return r;
}

static inline void shr1_u256(U256& a) {
    a.w[0] = (a.w[0] >> 1) | (a.w[1] << 63);
    a.w[1] = (a.w[1] >> 1) | (a.w[2] << 63);
    a.w[2] = (a.w[2] >> 1) | (a.w[3] << 63);
    a.w[3] >>= 1;
}

static inline U256 mul_u256_u64(const U256& a, u64 m) {
    U256 r;
    u128 c = 0;
    for (int i = 0; i < 4; ++i) {
        u128 p = static_cast<u128>(a.w[i]) * m + c;
        r.w[i] = static_cast<u64>(p);
        c = p >> 64;
    }
    return r;
}

static inline u64 mod_u256_u64(const U256& a, u64 m) {
    u128 rem = 0;
    for (int i = 3; i >= 0; --i) {
        rem = ((rem << 64) | a.w[i]) % m;
    }
    return static_cast<u64>(rem);
}

// Overflow-free modular addition & multiplication for U256 (mod m < 2^255)
static inline U256 add_mod_u256(const U256& a, const U256& b, const U256& m) {
    u64 c = 0;
    U256 s = add_u256(a, b, &c);
    if (c || cmp_u256(s, m) >= 0) s = sub_u256(s, m);
    return s;
}

static U256 mul_mod_u256(U256 a, U256 b, const U256& m) {
    U256 res{{0, 0, 0, 0}};
    if (cmp_u256(a, m) >= 0) a = sub_u256(a, m);
    while (!b.is_zero()) {
        if (b.is_odd()) res = add_mod_u256(res, a, m);
        a = add_mod_u256(a, a, m);
        shr1_u256(b);
    }
    return res;
}

static U256 pow_mod_u256(U256 base, U256 exp, const U256& m) {
    U256 res = U256::from_u64(1);
    while (!exp.is_zero()) {
        if (exp.is_odd()) res = mul_mod_u256(res, base, m);
        base = mul_mod_u256(base, base, m);
        shr1_u256(exp);
    }
    return res;
}

static bool is_prime_u256(const U256& n) {
    if (n.w[3] == 0 && n.w[2] == 0 && n.w[1] == 0 && n.w[0] < 2) return false;
    static const u64 sp[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53};
    for (u64 p : sp) {
        u64 rem = mod_u256_u64(n, p);
        if (rem == 0) {
            return (n.w[3] == 0 && n.w[2] == 0 && n.w[1] == 0 && n.w[0] == p);
        }
    }
    U256 n_minus_1 = sub_u256(n, U256::from_u64(1));
    U256 d = n_minus_1;
    int s = 0;
    while (!d.is_odd()) {
        shr1_u256(d);
        ++s;
    }
    static const u64 bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 a : bases) {
        U256 x = pow_mod_u256(U256::from_u64(a), d, n);
        if (cmp_u256(x, U256::from_u64(1)) == 0 || cmp_u256(x, n_minus_1) == 0) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod_u256(x, x, n);
            if (cmp_u256(x, n_minus_1) == 0) {
                comp = false;
                break;
            }
        }
        if (comp) return false;
    }
    return true;
}

// ==================== TIER 1 (< 2^64) & TIER 2 (< 2^81, DETERMINISTIC!) ====================
static inline u64 mul_mod_u64(u64 a, u64 b, u64 m) {
    return static_cast<u64>((static_cast<u128>(a) * b) % m);
}

static inline u64 pow_mod_u64(u64 a, u64 e, u64 m) {
    u64 r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mul_mod_u64(r, a, m);
        a = mul_mod_u64(a, a, m);
        e >>= 1;
    }
    return r;
}

// Exact overflow-free u128 modular multiplication for moduli < 2^88 (16-bit chunked shift, 4 steps!)
static inline u128 mul_mod_u128(u128 a, u128 b, u128 m) {
    a %= m;
    b %= m;
    if (a <= 0xFFFFFFFFULL && b <= 0xFFFFFFFFULL) return (a * b) % m;
    // Split b into 32-bit chunks (since m < 2^88, (res << 32) < 2^120, never overflows u128!)
    u64 b_hi = static_cast<u64>(b >> 64);
    u64 b_lo = static_cast<u64>(b);
    u128 res = 0;
    if (b_hi > 0) {
        res = (a * (b_hi >> 32)) % m;
        res = ((res << 32) + a * (b_hi & 0xFFFFFFFFULL)) % m;
        res = ((res << 32) + a * (b_lo >> 32)) % m;
        res = ((res << 32) + a * (b_lo & 0xFFFFFFFFULL)) % m;
    } else {
        u64 top = b_lo >> 32;
        if (top > 0) res = (a * top) % m;
        res = ((res << 32) + a * (b_lo & 0xFFFFFFFFULL)) % m;
    }
    return res;
}

static u128 pow_mod_u128(u128 a, u128 e, u128 m) {
    u128 r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mul_mod_u128(r, a, m);
        a = mul_mod_u128(a, a, m);
        e >>= 1;
    }
    return r;
}

static bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    static const u64 sp[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : sp) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;
    static const u64 bases[] = {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL};
    for (u64 a : bases) {
        u64 am = a % n;
        if (am == 0) continue;
        u64 x = pow_mod_u64(am, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod_u64(x, x, n);
            if (x == n - 1) {
                comp = false;
                break;
            }
        }
        if (comp) return false;
    }
    return true;
}

// Deterministic for ALL integers < 3.317e24 (> 2^81 >> 2^66) via Sorenson-Webster 12 prime bases!
static bool is_prime_u128(u128 n) {
    if (n <= 0xFFFFFFFFFFFFFFFFULL) return is_prime_u64(static_cast<u64>(n));
    static const u64 bases12[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : bases12) {
        if (n % p == 0) return false;
    }
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        ++s;
    }
    for (u64 a : bases12) {
        u128 x = pow_mod_u128(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod_u128(x, x, n);
            if (x == n - 1) {
                comp = false;
                break;
            }
        }
        if (comp) return false;
    }
    return true;
}

static const std::vector<u64>& factor_primes() {
    static std::vector<u64> ps;
    if (ps.empty()) {
        const int LIM = 65536;
        std::vector<uint8_t> comp(LIM + 1, 0);
        for (int i = 2; i <= LIM; ++i) {
            if (!comp[i]) {
                ps.push_back(i);
                if (1LL * i * i <= LIM)
                    for (int j = i * i; j <= LIM; j += i) comp[j] = 1;
            }
        }
    }
    return ps;
}

static u64 provable_tau_lb_u128(u128 m, u64 target_gt) {
    u64 t = 1;
    for (u64 p : factor_primes()) {
        if (static_cast<u128>(p) * p > m) break;
        if (m % p == 0) {
            u64 e = 0;
            do {
                m /= p;
                ++e;
            } while (m % p == 0);
            t *= (e + 1);
            if (m > 1 && t * 2 > target_gt) return t * 2;
            if (t > target_gt) return t;
        }
    }
    if (m > 1) {
        if (is_prime_u128(m)) {
            t *= 2;
        } else {
            long double ld = static_cast<long double>(m);
            u128 rt = static_cast<u128>(std::sqrt(ld));
            while (rt * rt < m) ++rt;
            while (rt * rt > m) --rt;
            t *= (rt * rt == m) ? 3 : 4;
        }
    }
    return t;
}

static std::string fmt_u128(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

struct SievePrime8 {
    u64 p;
    int cnt;
    u64 bad_k[8];
};

// The 8 Matryoshka Shifts: r ∈ {2, 4, 6, 10, 12, 18, 20, 24}
// p | ((360360 / r) * k - 1)  <=>  360360 * k ≡ r (mod p)  <=>  k ≡ r * 360360^{-1} (mod p)
static constexpr u64 RINGS_8[8] = {2, 4, 6, 10, 12, 18, 20, 24};

// Run a 220-bit High-Altitude Dyadic Layer Probe across 2^66, 2^88, 2^110, 2^140, 2^180, 2^220!
static void run_220bit_dyadic_altitude_probe(const std::vector<SievePrime8>& all_sp, const std::string& report_path) {
    const int layers[] = {66, 88, 110, 140, 180, 220};
    std::ofstream rep(report_path);
    rep << "{\n  \"engine\": \"8-Ring 256-Bit Matryoshka Dyadic Layer Probe (up to 2^220)\",\n  \"layers\": [\n";
    const u64 SAMPLE_K = 262144ULL; // 2^18 k-steps per 220-bit layer probe (~9.45e10 n-width slice at 2^L)
    std::vector<u64> dead(SAMPLE_K >> 6);

    for (size_t li = 0; li < 6; ++li) {
        int L = layers[li];
        auto t0 = std::chrono::steady_clock::now();
        // Base k_0 = ceil(2^L / 360360) -> compute 2^(L - 19) * ... or exact division of U256::pow2(L) by 360360:
        U256 two_L = U256::pow2(L);
        // Divide two_L by STEP_N = 360360
        U256 k0{{0, 0, 0, 0}};
        u128 rem = 0;
        for (int i = 3; i >= 0; --i) {
            u128 cur = (rem << 64) | two_L.w[i];
            k0.w[i] = static_cast<u64>(cur / STEP_N);
            rem = cur % STEP_N;
        }
        if (rem != 0) k0 = add_u256(k0, U256::from_u64(1));

        std::fill(dead.begin(), dead.end(), 0ULL);
        for (const auto& sp : all_sp) {
            u64 p = sp.p;
            u64 k0_mod = mod_u256_u64(k0, p);
            for (int j = 0; j < sp.cnt; ++j) {
                u64 off = (sp.bad_k[j] + p - k0_mod) % p;
                for (u64 idx = off; idx < SAMPLE_K; idx += p) {
                    dead[idx >> 6] |= (1ULL << (idx & 63));
                }
            }
        }
        u64 bit_surv = 0;
        u64 q12_primes = 0;
        u64 pair_primes = 0;
        u64 quad_primes = 0;
        for (u64 w = 0; w < (SAMPLE_K >> 6); ++w) {
            u64 alive = ~dead[w];
            while (alive) {
                int bit = __builtin_ctzll(alive);
                alive &= (alive - 1);
                ++bit_surv;
                u64 delta = (w << 6) + bit;
                U256 k = add_u256(k0, U256::from_u64(delta));
                // q12 = 30030 * k - 1
                U256 q12 = sub_u256(mul_u256_u64(k, 30030ULL), U256::from_u64(1));
                if (!is_prime_u256(q12)) continue;
                ++q12_primes;
                U256 q6 = sub_u256(mul_u256_u64(k, 60060ULL), U256::from_u64(1));
                if (!is_prime_u256(q6)) continue;
                ++pair_primes;
                U256 q4 = sub_u256(mul_u256_u64(k, 90090ULL), U256::from_u64(1));
                if (!is_prime_u256(q4)) continue;
                U256 q2 = sub_u256(mul_u256_u64(k, 180180ULL), U256::from_u64(1));
                if (!is_prime_u256(q2)) continue;
                ++quad_primes;
            }
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        rep << "    {\"layer_bits\": " << L
            << ", \"slice_n_span\": " << (static_cast<double>(SAMPLE_K) * STEP_N)
            << ", \"sieve_survivors_of_262144\": " << bit_surv
            << ", \"survival_ratio\": " << (static_cast<double>(bit_surv) / SAMPLE_K)
            << ", \"q12_primes\": " << q12_primes
            << ", \"sophie_germain_pairs\": " << pair_primes
            << ", \"cunningham_4tuples\": " << quad_primes
            << ", \"sec\": " << dt << "}" << (li + 1 < 6 ? "," : "") << "\n";
    }
    rep << "  ]\n}\n";
    rep.close();
}

int main(int argc, char** argv) {
    // Default continuous target: 2^66 = 73,786,976,294,838,206,464 (~7.38e19)
    u128 start_n = 79000000000000000ULL;
    u128 target_n = (static_cast<u128>(1) << 66);
    int num_threads = 8;
    std::string state_path = "ERDOS_647_ZEUS_STATE.json";
    std::string probe_path = "ERDOS_647_MATRYOSHKA8_220BIT_REPORT.json";

    if (argc >= 2) {
        // Parse decimal u128 start_n
        u128 v = 0;
        for (const char* p = argv[1]; *p >= '0' && *p <= '9'; ++p) v = v * 10 + (*p - '0');
        start_n = v;
    }
    if (argc >= 3) {
        if (std::strcmp(argv[2], "2^66") == 0) {
            target_n = (static_cast<u128>(1) << 66);
        } else {
            u128 v = 0;
            for (const char* p = argv[2]; *p >= '0' && *p <= '9'; ++p) v = v * 10 + (*p - '0');
            if (v > 0) target_n = v;
        }
    }
    if (argc >= 4) num_threads = std::max(1, std::atoi(argv[3]));
    if (argc >= 5) state_path = argv[4];
    if (argc >= 6) probe_path = argv[5];

    factor_primes();

    // Build 8-Ring forbidden residues for all primes 17 <= p <= 32749
    std::vector<SievePrime8> all_sp;
    std::vector<SievePrime8> fold_sp; // 17, 19, 23
    std::vector<SievePrime8> main_sp; // 29 .. 32749

    for (u64 p : factor_primes()) {
        if (p < 17) continue;
        if (p > 32749) break;
        SievePrime8 sp;
        sp.p = p;
        sp.cnt = 0;
        u64 inv_step = pow_mod_u64(STEP_N % p, p - 2, p);
        for (int j = 0; j < 8; ++j) {
            u64 bad = (RINGS_8[j] * inv_step) % p;
            bool dup = false;
            for (int t = 0; t < sp.cnt; ++t) {
                if (sp.bad_k[t] == bad) { dup = true; break; }
            }
            if (!dup) sp.bad_k[sp.cnt++] = bad;
        }
        all_sp.push_back(sp);
        if (p <= 23) fold_sp.push_back(sp);
        else main_sp.push_back(sp);
    }

    // 1. Run 220-bit High-Altitude Dyadic Layer Probe (2^66 .. 2^220) first!
    std::printf("[Matryoshka8-256bit] Running 220-bit dyadic layer probe (2^66 .. 2^220)...\n");
    std::fflush(stdout);
    run_220bit_dyadic_altitude_probe(all_sp, probe_path);
    std::printf("[Matryoshka8-256bit] 220-bit probe saved to %s!\n", probe_path.c_str());
    std::fflush(stdout);

    // 2. Build pre-folded 7,429-word (17 * 19 * 23) bitmask table (`475,456` bits = 7,429 u64 words)
    std::vector<u64> fold_table(FOLD_PERIOD, 0ULL);
    const u64 fold_bits = FOLD_PERIOD * 64ULL;
    for (const auto& sp : fold_sp) {
        u64 p = sp.p;
        for (int j = 0; j < sp.cnt; ++j) {
            for (u64 idx = sp.bad_k[j]; idx < fold_bits; idx += p) {
                fold_table[idx >> 6] |= (1ULL << (idx & 63));
            }
        }
    }

    const u64 start_k = static_cast<u64>(start_n / STEP_N);
    const u64 start_block = start_k / BLOCK_K;
    const u64 total_k = static_cast<u64>(target_n / STEP_N) + 1;
    const u64 total_blocks = (total_k + BLOCK_K - 1) / BLOCK_K;

    std::atomic<u64> next_block{start_block};
    std::atomic<u64> done_blocks{start_block};
    std::atomic<u64> bit_survivors{0};
    std::atomic<u64> quad_count{0};
    std::atomic<u64> oct_survivors{0};
    std::atomic<u64> solution_found{0};

    std::mutex rec_mtx;
    u64 best_min_excess = 4;
    u128 best_min_excess_n = 4071940792920ULL;
    u64 best_killer_r = 24;

    std::vector<u64> fast_shifts;
    for (u64 r = 1; r <= 2520; ++r) {
        if (r == 1 || r == 2 || r == 3 || r == 4 || r == 6 || r == 12) continue;
        if (r % 6 == 0 || r % 8 == 0 || r % 10 == 0 || r % 14 == 0) fast_shifts.push_back(r);
    }

    auto t_start = std::chrono::steady_clock::now();
    const u128 start_verified_n = static_cast<u128>(start_block) * BLOCK_K * STEP_N;

    auto write_checkpoint = [&](bool finished) {
        std::lock_guard<std::mutex> lk(rec_mtx);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        u64 db = done_blocks.load();
        u128 verified_n = static_cast<u128>(db) * BLOCK_K * STEP_N;
        if (verified_n > target_n) verified_n = target_n;
        double delta_n = static_cast<double>(verified_n > start_verified_n ? (verified_n - start_verified_n) : 0);
        double log10_vn = verified_n > 0 ? std::log10(static_cast<double>(verified_n)) : 0.0;
        double log2_vn = verified_n > 0 ? std::log2(static_cast<double>(verified_n)) : 0.0;

        std::ofstream out(state_path + ".tmp");
        out << "{\n"
            << "  \"problem\": \"Erdos647.erdos_647\",\n"
            << "  \"engine\": \"8-Ring 256-Bit (220+ Bit) Matryoshka Segmented Wheel\",\n"
            << "  \"prize\": \"£25\",\n"
            << "  \"status\": \"" << (solution_found.load() ? "SOLUTION_FOUND" : (finished ? "REACHED_2_POW_66_NO_SOLUTION" : "HUNTING_8RING_256BIT_MATRYOSHKA_TO_2_POW_66")) << "\",\n"
            << "  \"threads\": " << num_threads << ",\n"
            << "  \"contiguous_from_n\": 25,\n"
            << "  \"handoff_n\": \"" << fmt_u128(start_verified_n) << "\",\n"
            << "  \"target_n\": \"" << fmt_u128(target_n) << "\",\n"
            << "  \"verified_up_to_n_str\": \"" << fmt_u128(verified_n) << "\",\n"
            << "  \"verified_log10_n\": " << log10_vn << ",\n"
            << "  \"verified_dyadic_layer_log2\": " << log2_vn << ",\n"
            << "  \"past_10_pow_17_world_record\": " << (verified_n >= 100000000000000000ULL ? "true" : "false") << ",\n"
            << "  \"blocks_done\": " << db << ",\n"
            << "  \"blocks_total\": " << total_blocks << ",\n"
            << "  \"matryoshka8_bit_survivors\": " << bit_survivors.load() << ",\n"
            << "  \"cunningham_4tuples_tested\": " << quad_count.load() << ",\n"
            << "  \"solutions_gt_24_found\": " << solution_found.load() << ",\n"
            << "  \"tightest_quadruple_excess_seen\": " << best_min_excess << ",\n"
            << "  \"tightest_quadruple_n\": \"" << fmt_u128(best_min_excess_n) << "\",\n"
            << "  \"tightest_quadruple_killer_shift_r\": " << best_killer_r << ",\n"
            << "  \"elapsed_sec\": " << dt << ",\n"
            << "  \"effective_n_per_sec\": " << (dt > 0.01 ? delta_n / dt : 0.0) << "\n"
            << "}\n";
        out.close();
        std::rename((state_path + ".tmp").c_str(), state_path.c_str());
    };

    // Precompute modular inverse of 64 mod 7429 so we jump directly to word offset in fold_table!
    // 64 * inv64 ≡ 1 (mod 7429) -> let's find inv64 by brute loop once:
    u64 inv64_fold = 0;
    for (u64 x = 1; x < FOLD_PERIOD; ++x) {
        if ((64ULL * x) % FOLD_PERIOD == 1ULL) { inv64_fold = x; break; }
    }

    auto worker = [&](int tid) {
        std::vector<u64> dead_bits(BLOCK_WORDS);
        while (true) {
            u64 b = next_block.fetch_add(1);
            if (b >= total_blocks) break;
            u64 base_k = b * BLOCK_K;
            u64 end_k = std::min(total_k, base_k + BLOCK_K);

            // Fast memcpy initialization of 17 * 19 * 23 folded bitmask!
            // base_k = 64 * (b * BLOCK_WORDS), so word w corresponds to bit 64*(b*BLOCK_WORDS + w).
            // Notice word index t in fold_table has starting bit 64*t (mod 64*7429), so t = (b * BLOCK_WORDS) % FOLD_PERIOD!
            u64 fold_idx = (b % FOLD_PERIOD * (BLOCK_WORDS % FOLD_PERIOD)) % FOLD_PERIOD;
            u64 copied = 0;
            while (copied < BLOCK_WORDS) {
                u64 chunk = std::min(FOLD_PERIOD - fold_idx, BLOCK_WORDS - copied);
                std::memcpy(&dead_bits[copied], &fold_table[fold_idx], chunk * sizeof(u64));
                copied += chunk;
                fold_idx = 0;
            }

            // Sieve primes 29 <= p <= 32749 across all 8 Matryoshka rings!
            for (const auto& sp : main_sp) {
                u64 p = sp.p;
                u64 base_mod = base_k % p;
                for (int j = 0; j < 8; ++j) {
                    u64 off = sp.bad_k[j] >= base_mod ? (sp.bad_k[j] - base_mod) : (sp.bad_k[j] + p - base_mod);
                    for (u64 idx = off; idx < BLOCK_K; idx += p) {
                        dead_bits[idx >> 6] |= (1ULL << (idx & 63));
                    }
                }
            }

            u64 local_surv = 0;
            u64 local_quads = 0;
            const bool fits_u64 = (static_cast<u128>(end_k) * STEP_N < static_cast<u128>(0xFFFFFFFFFFFFFFFFULL));

            for (u64 w = 0; w < BLOCK_WORDS; ++w) {
                u64 alive = ~dead_bits[w];
                while (alive) {
                    int bit = __builtin_ctzll(alive);
                    alive &= (alive - 1);
                    u64 k = base_k + (w << 6) + bit;
                    if (k < 2 || k >= end_k) continue;
                    ++local_surv;

                    if (fits_u64) {
                        u64 q12 = 30030ULL * k - 1;
                        if (!is_prime_u64(q12)) continue;
                        u64 q6 = 60060ULL * k - 1;
                        if (!is_prime_u64(q6)) continue;
                        u64 q4 = 90090ULL * k - 1;
                        if (!is_prime_u64(q4)) continue;
                        u64 q2 = 180180ULL * k - 1;
                        if (!is_prime_u64(q2)) continue;
                    } else {
                        u128 k128 = static_cast<u128>(k);
                        if (!is_prime_u128(30030ULL * k128 - 1)) continue;
                        if (!is_prime_u128(60060ULL * k128 - 1)) continue;
                        if (!is_prime_u128(90090ULL * k128 - 1)) continue;
                        if (!is_prime_u128(180180ULL * k128 - 1)) continue;
                    }

                    ++local_quads;
                    u128 n = static_cast<u128>(k) * STEP_N;

                    bool killed = false;
                    u64 killer_r = 0;
                    u64 killer_excess = 0;

                    for (u64 r : fast_shifts) {
                        u64 t_lb = provable_tau_lb_u128(n - r, r + 2);
                        if (t_lb > r + 2) {
                            killed = true;
                            killer_r = r;
                            killer_excess = t_lb - r;
                            break;
                        }
                    }

                    if (!killed) {
                        u64 r_lim = static_cast<u64>(140.0 * std::pow(static_cast<double>(n), 1.0 / 6.0)) + 20;
                        for (u64 r = 1; r <= r_lim; ++r) {
                            u64 t_lb = provable_tau_lb_u128(n - r, r + 2);
                            if (t_lb > r + 2) {
                                killed = true;
                                killer_r = r;
                                killer_excess = t_lb - r;
                                break;
                            }
                        }
                    }

                    if (!killed) {
                        solution_found.store(k);
                        std::printf("\n[!!! ERDOS 647 SOLUTION FOUND !!!] n = %s (k = %llu)\n",
                                    fmt_u128(n).c_str(), static_cast<unsigned long long>(k));
                        std::fflush(stdout);
                    } else {
                        std::lock_guard<std::mutex> lk(rec_mtx);
                        if (killer_excess < best_min_excess) {
                            best_min_excess = killer_excess;
                            best_min_excess_n = n;
                            best_killer_r = killer_r;
                        }
                    }
                }
            }

            bit_survivors.fetch_add(local_surv);
            quad_count.fetch_add(local_quads);
            u64 db = done_blocks.fetch_add(1) + 1;
            if (tid == 0 && ((db - start_block) % 128 == 0 || db == total_blocks)) {
                write_checkpoint(false);
                double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                u128 vn = static_cast<u128>(db) * BLOCK_K * STEP_N;
                if (vn > target_n) vn = target_n;
                double delta_n = static_cast<double>(vn > start_verified_n ? (vn - start_verified_n) : 0);
                std::printf("[Matryoshka8-256bit] verified_n=%s (10^%.3f, 2^%.2f) | quads=%llu | sol=%llu | rate=%.2e n/s | dt=%.1fs\n",
                            fmt_u128(vn).c_str(),
                            vn > 0 ? std::log10(static_cast<double>(vn)) : 0.0,
                            vn > 0 ? std::log2(static_cast<double>(vn)) : 0.0,
                            static_cast<unsigned long long>(quad_count.load()),
                            static_cast<unsigned long long>(solution_found.load()),
                            dt > 0.01 ? delta_n / dt : 0.0,
                            dt);
                std::fflush(stdout);
            }
        }
    };

    std::printf("[Matryoshka8-256bit] Launching %d threads from n=%s -> target=%s (2^66)...\n",
                num_threads, fmt_u128(start_verified_n).c_str(), fmt_u128(target_n).c_str());
    std::fflush(stdout);

    std::vector<std::thread> pool;
    for (int t = 0; t < num_threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    write_checkpoint(true);
    return 0;
}
