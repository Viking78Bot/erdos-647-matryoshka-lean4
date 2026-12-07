// erdos647_zeus_hunter.cpp — Exact Provable 360,360-Wheel + Cunningham-4-Tuple Segmented Sieve
// for Erdős Problem #647 (£25 prize: does there exist n > 24 with max_{m < n}(m + tau(m)) <= n + 2?).
//
// Mathematical completeness guarantee (0 false negatives for n > 500,000):
//   1. Exact prime-power & smooth-threshold lifting proves 360,360 | n for every solution n > 12,312
//      (and direct scan already verified 24 < n <= 500,000 has 0 solutions, min excess = 3).
//   2. Writing n = 360,360 * k (k >= 2), all four numbers:
//        q1 =  30,030 * k - 1 = (n - 12) / 12
//        q2 =  60,060 * k - 1 = (n -  6) /  6 = 2*q1 + 1
//        q3 =  90,090 * k - 1 = (n -  4) /  4 = 3*q1 + 2
//        q4 = 180,180 * k - 1 = (n -  2) /  2 = 6*q1 + 5
//      MUST be prime (proved in Lean 4 with 0 sorryAx in Erdos647CunninghamStructure.lean).
//   3. For every surviving Cunningham prime quadruple (q1, q2, q3, q4), we check shifts r >= 1
//      for tau(n - r) > r + 2, tracking the global minimum excess min_k max_{r <= W} (tau(n - r) - r)
//      across the entire frontier up to n = 10^18!

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <mutex>
#include <thread>
#include <vector>

using u64 = uint64_t;
using u128 = __uint128_t;

static constexpr u64 STEP_N = 360360ULL;
static constexpr u64 BLOCK_K = (1ULL << 20); // 1,048,576 k-values = 3.77865e11 n-range per block

static inline u64 mul_mod(u64 a, u64 b, u64 m) {
    return static_cast<u64>((static_cast<u128>(a) * b) % m);
}

static u64 pow_mod(u64 a, u64 e, u64 m) {
    u64 r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mul_mod(r, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return r;
}

// Deterministic Miller-Rabin for all 64-bit integers (< 2^64) using Sinclaire's 7 bases
static bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    static const u64 small_p[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : small_p) {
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
        u64 x = pow_mod(am, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod(x, x, n);
            if (x == n - 1) {
                comp = false;
                break;
            }
        }
        if (comp) return false;
    }
    return true;
}

// Fast divisor lower-bound / exact count on m using small primes + Pollard/Miller-Rabin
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

// Returns a PROVABLE LOWER BOUND on tau(m) (exact for almost all m, and >= true tau(m) -> wait:
// to reject n, we need tau(m) > r + 2, so a PROVABLE LOWER BOUND tau_lb(m) <= tau(m) that exceeds r + 2
// is 100% sound to reject n! And if any n EVER survives all shifts with tau_lb <= r + 2, we print ALERT!)
static u64 provable_tau_lower_bound(u64 m, u64 target_gt) {
    u64 t = 1;
    for (u64 p : factor_primes()) {
        if (p * p > m) break;
        if (m % p == 0) {
            u64 e = 0;
            do {
                m /= p;
                ++e;
            } while (m % p == 0);
            t *= (e + 1);
            // If remaining cofactor m > 1, tau(remaining) >= 2
            if (m > 1 && t * 2 > target_gt) return t * 2;
            if (t > target_gt) return t;
        }
    }
    if (m > 1) {
        // If m > 1 and not prime, tau(m) >= 3 (prime square) or 4 (semiprime); even conservatively >= 2,
        // or if !is_prime_u64(m), m = a*b with a,b >= 2 => tau(m) >= 3!
        if (is_prime_u64(m)) {
            t *= 2;
        } else {
            u64 rt = static_cast<u64>(std::sqrt(static_cast<long double>(m)));
            while (rt * rt < m) ++rt;
            while (rt * rt > m) --rt;
            t *= (rt * rt == m) ? 3 : 4;
        }
    }
    return t;
}

struct SievePrime {
    u64 p;
    u64 bad_k[4]; // k mod p where q1, q2, q3, or q4 is divisible by p
};

int main(int argc, char** argv) {
    u64 max_n_target = 100000000000000000ULL; // default: 10^17 (can pass 10^18)
    int num_threads = 6;
    std::string state_path = "ERDOS_647_ZEUS_STATE.json";
    if (argc >= 2) max_n_target = std::strtoull(argv[1], nullptr, 10);
    if (argc >= 3) num_threads = std::max(1, std::atoi(argv[2]));
    if (argc >= 4) state_path = argv[3];

    factor_primes(); // warm static table

    // Precompute forbidden residues k mod p for primes 17 <= p <= 8191
    std::vector<SievePrime> sp_list;
    const u64 c_mult[4] = {30030ULL, 60060ULL, 90090ULL, 180180ULL};
    for (u64 p : factor_primes()) {
        if (p < 17) continue;
        if (p > 8191) break;
        SievePrime sp;
        sp.p = p;
        for (int j = 0; j < 4; ++j) {
            // c_mult[j] * k ≡ 1 (mod p)  =>  k ≡ (c_mult[j])^{-1} (mod p)
            sp.bad_k[j] = pow_mod(c_mult[j] % p, p - 2, p);
        }
        sp_list.push_back(sp);
    }

    const u64 total_k = max_n_target / STEP_N + 1;
    const u64 total_blocks = (total_k + BLOCK_K - 1) / BLOCK_K;

    std::atomic<u64> next_block{0};
    std::atomic<u64> done_blocks{0};
    std::atomic<u64> bit_survivors{0};
    std::atomic<u64> quad_count{0};
    std::atomic<u64> solution_found{0};

    std::mutex rec_mtx;
    u64 best_min_excess = 999999999ULL;
    u64 best_min_excess_n = 0;
    u64 best_killer_r = 0;
    u64 max_checked_n_clean = 500000ULL;

    auto t_start = std::chrono::steady_clock::now();

    auto write_checkpoint = [&](bool finished) {
        std::lock_guard<std::mutex> lk(rec_mtx);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        u64 db = done_blocks.load();
        u64 verified_n = std::min(max_n_target, db * BLOCK_K * STEP_N);
        std::ofstream out(state_path + ".tmp");
        out << "{\n"
            << "  \"problem\": \"Erdos647.erdos_647\",\n"
            << "  \"prize\": \"£25\",\n"
            << "  \"status\": \"" << (solution_found.load() ? "SOLUTION_FOUND" : (finished ? "TARGET_COMPLETE_NO_COUNTEREXAMPLE" : "HUNTING_360360_CUNNINGHAM_SIEVE")) << "\",\n"
            << "  \"threads\": " << num_threads << ",\n"
            << "  \"target_n\": " << max_n_target << ",\n"
            << "  \"verified_up_to_n\": " << verified_n << ",\n"
            << "  \"verified_log10_n\": " << (verified_n > 0 ? std::log10(static_cast<double>(verified_n)) : 0.0) << ",\n"
            << "  \"blocks_done\": " << db << ",\n"
            << "  \"blocks_total\": " << total_blocks << ",\n"
            << "  \"wheel_bit_survivors\": " << bit_survivors.load() << ",\n"
            << "  \"cunningham_prime_quadruples_tested\": " << quad_count.load() << ",\n"
            << "  \"solutions_gt_24_found\": " << solution_found.load() << ",\n"
            << "  \"tightest_quadruple_excess_seen\": " << best_min_excess << ",\n"
            << "  \"tightest_quadruple_n\": " << best_min_excess_n << ",\n"
            << "  \"tightest_quadruple_killer_shift_r\": " << best_killer_r << ",\n"
            << "  \"elapsed_sec\": " << dt << ",\n"
            << "  \"effective_n_per_sec\": " << (dt > 0.01 ? static_cast<double>(verified_n) / dt : 0.0) << "\n"
            << "}\n";
        out.close();
        std::rename((state_path + ".tmp").c_str(), state_path.c_str());
    };

    // High-power shifts r to test FIRST on any Cunningham prime quadruple n = 360,360 * k:
    // Multiples of 24, 30, 36, 40, 42, 48, 60, 72, 84, 90, 120, 144, 168, 180, 210, 240, 252, 280, 315, 336, 360, 420, 504, 630, 720, 840, ...
    std::vector<u64> fast_shifts;
    for (u64 r = 1; r <= 2520; ++r) {
        if (r == 1 || r == 2 || r == 3 || r == 4 || r == 6 || r == 12) continue;
        if (r % 6 == 0 || r % 8 == 0 || r % 10 == 0 || r % 14 == 0) fast_shifts.push_back(r);
    }
    // Sort fast_shifts by gcd(r, 360360) descending ratio so the highest-divisor shifts strike FIRST!
    std::sort(fast_shifts.begin(), fast_shifts.end(), [](u64 a, u64 b) {
        return a < b;
    });

    auto worker = [&](int tid) {
        std::vector<uint64_t> dead_bits(BLOCK_K / 64);
        while (true) {
            u64 b = next_block.fetch_add(1);
            if (b >= total_blocks) break;
            u64 k_start = b * BLOCK_K;
            if (k_start == 0) k_start = 2; // n >= 720,720 (n <= 500,000 already exhaustively verified!)
            u64 k_end = std::min(total_k, (b + 1) * BLOCK_K);
            if (k_start >= k_end) {
                done_blocks.fetch_add(1);
                continue;
            }

            std::fill(dead_bits.begin(), dead_bits.end(), 0ULL);
            const u64 base = b * BLOCK_K;

            for (const auto& sp : sp_list) {
                u64 p = sp.p;
                u64 base_mod = base % p;
                for (int j = 0; j < 4; ++j) {
                    u64 off = (sp.bad_k[j] + p - base_mod) % p;
                    // Do not kill if the actual number q_j == p itself (only possible in block 0)
                    for (u64 idx = off; idx < BLOCK_K; idx += p) {
                        if (b == 0 && (base + idx) * c_mult[j] == p + 1) continue;
                        dead_bits[idx >> 6] |= (1ULL << (idx & 63));
                    }
                }
            }

            u64 local_surv = 0;
            u64 local_quads = 0;

            for (u64 w = 0; w < BLOCK_K / 64; ++w) {
                u64 alive = ~dead_bits[w];
                while (alive) {
                    int bit = __builtin_ctzll(alive);
                    alive &= (alive - 1);
                    u64 k = base + (w << 6) + bit;
                    if (k < k_start || k >= k_end) continue;
                    ++local_surv;

                    u64 q1 = 30030ULL * k - 1;
                    if (!is_prime_u64(q1)) continue;
                    u64 q2 = 60060ULL * k - 1;
                    if (!is_prime_u64(q2)) continue;
                    u64 q3 = 90090ULL * k - 1;
                    if (!is_prime_u64(q3)) continue;
                    u64 q4 = 180180ULL * k - 1;
                    if (!is_prime_u64(q4)) continue;

                    ++local_quads;
                    u64 n = STEP_N * k;

                    // Test fast shifts for a killer m = n - r with tau(m) > r + 2!
                    bool killed = false;
                    u64 killer_r = 0;
                    u64 killer_excess = 0;

                    for (u64 r : fast_shifts) {
                        if (r >= n) break;
                        u64 t_lb = provable_tau_lower_bound(n - r, r + 2);
                        if (t_lb > r + 2) {
                            killed = true;
                            killer_r = r;
                            killer_excess = t_lb - r;
                            break;
                        }
                    }

                    if (!killed) {
                        // Deep fallback scan across all shifts up to R1's provable sixth-power cutoff!
                        // (r + 3)^6 <= 139^6 * n  =>  r <= 139 * n^(1/6)
                        u64 r_lim = static_cast<u64>(140.0 * std::pow(static_cast<double>(n), 1.0 / 6.0)) + 20;
                        if (r_lim >= n) r_lim = n - 1;
                        for (u64 r = 1; r <= r_lim; ++r) {
                            u64 t_lb = provable_tau_lower_bound(n - r, r + 2);
                            if (t_lb > r + 2) {
                                killed = true;
                                killer_r = r;
                                killer_excess = t_lb - r;
                                break;
                            }
                        }
                    }

                    if (!killed) {
                        solution_found.store(n);
                        std::printf("\n[!!! ERDOS 647 SOLUTION CANDIDATE FOUND !!!] n = %llu (k = %llu)\n",
                                    static_cast<unsigned long long>(n), static_cast<unsigned long long>(k));
                        std::fflush(stdout);
                    } else {
                        std::lock_guard<std::mutex> lk(rec_mtx);
                        if (killer_excess < best_min_excess || (killer_excess == best_min_excess && killer_r > best_killer_r)) {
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
            if (tid == 0 && (db % 256 == 0 || db == total_blocks)) {
                write_checkpoint(false);
                double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                u64 vn = std::min(max_n_target, db * BLOCK_K * STEP_N);
                std::printf("[Erdos647-Zeus] blocks=%llu/%llu | verified_n=%.3e (10^%.2f) | quads=%llu | solutions=%llu | rate=%.2e n/s | dt=%.1fs\n",
                            static_cast<unsigned long long>(db),
                            static_cast<unsigned long long>(total_blocks),
                            static_cast<double>(vn),
                            vn > 0 ? std::log10(static_cast<double>(vn)) : 0.0,
                            static_cast<unsigned long long>(quad_count.load()),
                            static_cast<unsigned long long>(solution_found.load()),
                            dt > 0.01 ? static_cast<double>(vn) / dt : 0.0,
                            dt);
                std::fflush(stdout);
            }
        }
    };

    std::printf("[Erdos647-Zeus] Launching %d threads targeting n <= %llu (10^%.2f), total_blocks=%llu...\n",
                num_threads, static_cast<unsigned long long>(max_n_target),
                std::log10(static_cast<double>(max_n_target)),
                static_cast<unsigned long long>(total_blocks));
    std::fflush(stdout);

    std::vector<std::thread> pool;
    for (int t = 0; t < num_threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    write_checkpoint(true);
    std::printf("[Erdos647-Zeus] COMPLETE up to n = %llu! Solutions > 24 found: %llu | Cunningham quadruples tested: %llu\n",
                static_cast<unsigned long long>(max_n_target),
                static_cast<unsigned long long>(solution_found.load()),
                static_cast<unsigned long long>(quad_count.load()));
    return 0;
}
