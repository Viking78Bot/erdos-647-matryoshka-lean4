import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1
import Mathlib

/-!
# Smooth-rough prime-factorization divisor split for `Erdos647.erdos_647.variants.infinite.R1.H1.R1.H1`

Splitting `m.primeFactors` at `B` and applying `e + 1 ≤ 2 ^ e` on primes `p > B` bounds
`m.divisors.card` by the product of the `≤ B` divisor factor and `2 ^ (∑_{p > B} v_p(m))`.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1.H1 := by
  intro h2 K
  obtain ⟨t, hKt, hprimes, hbound⟩ := h2 K
  refine ⟨t, hKt, hprimes, ?_⟩
  intro j hj0 hjK hjnot
  obtain ⟨B, hB⟩ := hbound j hj0 hjK hjnot
  set m : ℕ := 2520 * t - j
  have hm0 : m ≠ 0 := by omega
  have hsplit :
      (∏ p ∈ m.primeFactors.filter (· ≤ B), (m.factorization p + 1)) *
        (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ B), (m.factorization p + 1)) =
      ∏ p ∈ m.primeFactors, (m.factorization p + 1) :=
    Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ≤ B) (fun p => m.factorization p + 1)
  have hfilt : m.primeFactors.filter (fun p => ¬ p ≤ B) = m.primeFactors.filter (B < ·) := by
    ext p
    simp [not_le]
  have htail :
      (∏ p ∈ m.primeFactors.filter (B < ·), (m.factorization p + 1)) ≤
        2 ^ (∑ p ∈ m.primeFactors.filter (B < ·), m.factorization p) := by
    calc
      (∏ p ∈ m.primeFactors.filter (B < ·), (m.factorization p + 1))
          ≤ ∏ p ∈ m.primeFactors.filter (B < ·), 2 ^ (m.factorization p) :=
            Finset.prod_le_prod' (fun p _ => Nat.lt_two_pow_self)
      _ = 2 ^ (∑ p ∈ m.primeFactors.filter (B < ·), m.factorization p) :=
            Finset.prod_pow_eq_pow_sum _ _ _
  rw [Nat.card_divisors hm0, ← hsplit, hfilt]
  exact (Nat.mul_le_mul_left _ htail).trans hB
