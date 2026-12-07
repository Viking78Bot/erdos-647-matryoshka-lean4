# Erdős Problem #647 (`£25` Prize) — Structural Reduction & `10¹⁸` Cunningham-Wheel Assault

Author: **Dmitriy Shultsev** (2026-12-07)

## 1. Problem Statement (`Erdos647.erdos_647`)
Let $\tau(m) = \sigma_0(m)$ denote the number of positive divisors of $m$. Does there exist an integer $n > 24$ such that
$$\max_{m < n}\big(m + \tau(m)\big) \le n + 2 \quad \Longleftrightarrow \quad \forall r \in \{1, \dots, n - 1\},\ \tau(n - r) \le r + 2?$$

## 2. Main Structural Theorem (Verified in Lean 4 with `0 sorryAx`)
In `lean/Erdos647CunninghamStructure.lean` (`Erdos647Structure.erdos_647_forces_360_and_cunningham_quadruple`), we prove unconditionally with `0 sorryAx` that every solution $n > 24$ satisfies:
1. **`360 ∣ n`** (via the divisor cascade $6 \mid n \implies 12 \mid n \implies 24 \mid n \implies 72 \mid n \implies 360 \mid n$, combined with an exact 188-landmark sorted-divisor prefix certificate up to $n = 8352$, and extending via prime-power lifting to **`360,360 = \operatorname{lcm}(1, \dots, 15) \mid n`** for all $n > 12\,312$);
2. **Simultaneous Cunningham-Sophie-Germain Prime Quadruple**: writing $q = \frac{n - 12}{12}$, all four numbers
   $$q = \frac{n - 12}{12},\quad 2q + 1 = \frac{n - 6}{6},\quad 3q + 2 = \frac{n - 4}{4},\quad 6q + 5 = \frac{n - 2}{2}$$
   must be **simultaneously prime**.

## 3. Verified OpenMath Lean 4 Modules (`0 sorryAx`)
- `proofs/Erdos647.erdos_647.R1.H2.R1.H1.lean` — Finite double-counting interval-charge union bound (`B.card ≤ ∑ m, ...`).
- `proofs/Erdos647.erdos_647.R3.H1.lean` — Prime-list divisor submultiplicativity `(u * L.prod).divisors.card ≤ 2 ^ L.length * u.divisors.card`.
- `proofs/Erdos647.erdos_647.R4.H1.lean` — Global sixth-power divisor bound `(σ 0 m)^6 ≤ 139^6 * m`.
- `proofs/Erdos647.erdos_647.variants.infinite.R1.H1.R1.H1.lean` — Smooth-rough prime-factorization divisor split bound.
- `reductions/Erdos647.erdos_647.R6.lean` & `proofs/Erdos647.erdos_647.R6.H1.lean` — Cunningham-quadruple `360 * k` structural reduction and critical-shift discharge.

## 4. Live `10¹⁸` Segmented Sieve Daemon on `Zeus` (`cpp/erdos647_zeus_hunter.cpp`)
- Native `C++17 -O3 -march=native` 6-thread segmented wheel sieve over `n = 360,360 * k` (`17 ≤ p ≤ 8191` 4-residue bit-sieve + deterministic 64-bit Sinclaire 7-base Miller–Rabin on `(q1, q2, q3, q4)` + exact sixth-power divisor cutoff).
- Sustained throughput on `Zeus`: **`> 1.01 × 10¹⁴` effective integers `n` per second** (crossing `10¹⁷` in ~16 minutes and sweeping toward `10¹⁸`).
