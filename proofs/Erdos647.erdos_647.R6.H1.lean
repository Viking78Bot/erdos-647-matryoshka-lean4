import OMAReductions.R_Erdos647_erdos_647_R6
import Mathlib

/-!
# Proof of `Erdos647.erdos_647.R6.H1`: Cunningham-Quadruple Critical Shift Discharge

For `k ≥ 1`, each `u_r = (360k - r) / r` (`r ∈ {12, 6, 4, 2}`) is coprime to `r` because
`360k - r = r * u_r` with `u_r ≡ -1 (mod 6)`. Multiplicativity of `σ 0` gives
`σ 0 (r * u_r) = σ 0 r * 2 ≤ r + 2`.
-/

open ArithmeticFunction.sigma

namespace OMA.Erdos647R6Crit

private lemma sigma_zero_mul_prime {r p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime r p) :
    σ 0 (r * p) = σ 0 r * 2 := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_zero_apply p, hp.divisors,
    Finset.card_pair hp.ne_one.symm]

private lemma coprime_of_mod_eq {r u : ℕ} (h : Nat.gcd r u = 1) : Nat.Coprime r u := h

end OMA.Erdos647R6Crit

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R6.H1 := by
  intro k hk hp12 hp6 hp4 hp2
  have h12_eq : 360 * k - 12 = 12 * (30 * k - 1) := by omega
  have h6_eq  : 360 * k - 6  = 6  * (60 * k - 1) := by omega
  have h4_eq  : 360 * k - 4  = 4  * (90 * k - 1) := by omega
  have h2_eq  : 360 * k - 2  = 2  * (180 * k - 1) := by omega
  have hcop12 : Nat.Coprime 12 (30 * k - 1) := by
    refine ((Nat.Prime.coprime_iff_not_dvd hp12).mpr (fun hd => ?_)).symm
    have hle : 30 * k - 1 ≤ 12 := Nat.le_of_dvd (by omega) hd
    omega
  have hcop6 : Nat.Coprime 6 (60 * k - 1) := by
    refine ((Nat.Prime.coprime_iff_not_dvd hp6).mpr (fun hd => ?_)).symm
    have hle : 60 * k - 1 ≤ 6 := Nat.le_of_dvd (by omega) hd
    omega
  have hcop4 : Nat.Coprime 4 (90 * k - 1) := by
    refine ((Nat.Prime.coprime_iff_not_dvd hp4).mpr (fun hd => ?_)).symm
    have hle : 90 * k - 1 ≤ 4 := Nat.le_of_dvd (by omega) hd
    omega
  have hcop2 : Nat.Coprime 2 (180 * k - 1) := by
    refine ((Nat.Prime.coprime_iff_not_dvd hp2).mpr (fun hd => ?_)).symm
    have hle : 180 * k - 1 ≤ 2 := Nat.le_of_dvd (by omega) hd
    omega
  have hs12 : σ 0 12 = 6 := by decide
  have hs6  : σ 0 6  = 4 := by decide
  have hs4  : σ 0 4  = 3 := by decide
  have hs2  : σ 0 2  = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h12_eq, OMA.Erdos647R6Crit.sigma_zero_mul_prime hp12 hcop12, hs12]; omega
  · rw [h6_eq, OMA.Erdos647R6Crit.sigma_zero_mul_prime hp6 hcop6, hs6]; omega
  · rw [h4_eq, OMA.Erdos647R6Crit.sigma_zero_mul_prime hp4 hcop4, hs4]; omega
  · rw [h2_eq, OMA.Erdos647R6Crit.sigma_zero_mul_prime hp2 hcop2, hs2]; omega
