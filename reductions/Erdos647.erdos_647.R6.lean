import FormalConjectures.ErdosProblems.«647»

/-!
# Cunningham-Quadruple `360 * k` Reduction of Erdős Problem 647 (`Erdos647.erdos_647.R6`)

Every solution `n > 24` to Erdős Problem 647 is necessarily a multiple `n = 360 * k` (`k ≥ 1`)
whose generalized Cunningham quadruple `(30k - 1, 60k - 1, 90k - 1, 180k - 1)` consists of primes.
`H1` discharges the four critical shifts `r ∈ {2, 4, 6, 12}` directly from primality of the
quadruple, leaving `H2` to verify only the remaining non-critical shifts on `360 * k`.
-/

namespace OMA.R_Erdos647_erdos_647_R6

open ArithmeticFunction.sigma

/-- Primality of the Cunningham quadruple `(30k - 1, 60k - 1, 90k - 1, 180k - 1)` discharges
all four tight divisor-budget shifts `m ∈ {360k - 12, 360k - 6, 360k - 4, 360k - 2}`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (30 * k - 1).Prime → (60 * k - 1).Prime → (90 * k - 1).Prime → (180 * k - 1).Prime →
      (360 * k - 12) + σ 0 (360 * k - 12) ≤ 360 * k + 2 ∧
      (360 * k - 6) + σ 0 (360 * k - 6) ≤ 360 * k + 2 ∧
      (360 * k - 4) + σ 0 (360 * k - 4) ≤ 360 * k + 2 ∧
      (360 * k - 2) + σ 0 (360 * k - 2) ≤ 360 * k + 2

/-- Remaining non-critical shift condition on multiples `n = 360 * k` carrying a Cunningham
prime quadruple. -/
def H2 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧
    (30 * k - 1).Prime ∧ (60 * k - 1).Prime ∧ (90 * k - 1).Prime ∧ (180 * k - 1).Prime ∧
    ∀ m < 360 * k,
      m ≠ 360 * k - 12 → m ≠ 360 * k - 6 → m ≠ 360 * k - 4 → m ≠ 360 * k - 2 →
      m + σ 0 m ≤ 360 * k + 2

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647 := by
  intro hcrit hrem
  obtain ⟨k, hk, hp12, hp6, hp4, hp2, hother⟩ := hrem
  obtain ⟨hc12, hc6, hc4, hc2⟩ := hcrit k hk hp12 hp6 hp4 hp2
  letI : Nonempty (Fin (360 * k)) := ⟨⟨0, by omega⟩⟩
  refine ⟨360 * k, by omega, ciSup_le ?_⟩
  intro m
  by_cases h12 : (m : ℕ) = 360 * k - 12
  · simpa only [h12] using hc12
  by_cases h6 : (m : ℕ) = 360 * k - 6
  · simpa only [h6] using hc6
  by_cases h4 : (m : ℕ) = 360 * k - 4
  · simpa only [h4] using hc4
  by_cases h2 : (m : ℕ) = 360 * k - 2
  · simpa only [h2] using hc2
  exact hother m.val m.isLt h12 h6 h4 h2

end OMA.R_Erdos647_erdos_647_R6
