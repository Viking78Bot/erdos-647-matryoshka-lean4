import OMAReductions.R_Erdos647_erdos_647_R3
import Mathlib

/-!
# Prime-list divisor submultiplicativity for `Erdos647.erdos_647.R3.H1`

Every divisor `d` of `a * b` (with `a, b > 0`) maps injectively to `(gcd d a, d / gcd d a)` in
`a.divisors ×ˢ b.divisors`. Specializing `b` to primes and inducting over `L : List ℕ` proves
`(u * L.prod).divisors.card ≤ 2 ^ L.length * u.divisors.card`.
-/

namespace OMA.Erdos647DivisorSubmult

private lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  let f : ℕ → ℕ × ℕ := fun d => (Nat.gcd d a, d / Nat.gcd d a)
  have hmaps : ∀ d ∈ (a * b).divisors, f d ∈ a.divisors ×ˢ b.divisors := by
    intro d hd
    have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    set g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hg_a : g ∣ a := Nat.gcd_dvd_right d a
    have hg_d : g ∣ d := Nat.gcd_dvd_left d a
    have hmem_a : g ∈ a.divisors := Nat.mem_divisors.mpr ⟨hg_a, ha⟩
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul_dvd : g * (d / g) ∣ g * ((a / g) * b) := by
      have h1 : g * (d / g) = d := Nat.mul_div_cancel' hg_d
      have h2 : g * ((a / g) * b) = a * b := by
        rw [← mul_assoc, Nat.mul_div_cancel' hg_a]
      rwa [h1, h2]
    have hd'_dvd_ab : d / g ∣ (a / g) * b := Nat.dvd_of_mul_dvd_mul_left hg_pos hmul_dvd
    have hd'_dvd_b : d / g ∣ b := hcop.dvd_of_dvd_mul_left hd'_dvd_ab
    have hmem_b : d / g ∈ b.divisors := Nat.mem_divisors.mpr ⟨hd'_dvd_b, hb⟩
    exact Finset.mem_product.mpr ⟨hmem_a, hmem_b⟩
  have hinj : Set.InjOn f ↑(a * b).divisors := by
    intro d₁ _ d₂ _ hfeq
    have h1 : Nat.gcd d₁ a = Nat.gcd d₂ a := congrArg Prod.fst hfeq
    have h2 : d₁ / Nat.gcd d₁ a = d₂ / Nat.gcd d₂ a := congrArg Prod.snd hfeq
    calc
      d₁ = Nat.gcd d₁ a * (d₁ / Nat.gcd d₁ a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ a)).symm
      _ = Nat.gcd d₂ a * (d₂ / Nat.gcd d₂ a) := by rw [h2, h1]
      _ = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ a)
  calc
    (a * b).divisors.card ≤ (a.divisors ×ˢ b.divisors).card :=
      Finset.card_le_card_of_injOn f hmaps hinj
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

end OMA.Erdos647DivisorSubmult

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R3.H1 := by
  intro u L
  induction L generalizing u with
  | nil =>
    intro _
    simp
  | cons p ps ih =>
    intro hprime
    have hp : p.Prime := hprime p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    have hp_card : p.divisors.card = 2 := by
      rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
    calc
      (u * (p :: ps).prod).divisors.card
          = ((u * p) * ps.prod).divisors.card := by rw [List.prod_cons, mul_assoc]
      _ ≤ 2 ^ ps.length * (u * p).divisors.card := ih (u * p) hps
      _ ≤ 2 ^ ps.length * (u.divisors.card * p.divisors.card) :=
          Nat.mul_le_mul_left _ (OMA.Erdos647DivisorSubmult.card_divisors_mul_le u p)
      _ = 2 ^ (p :: ps).length * u.divisors.card := by
          rw [hp_card, List.length_cons, pow_succ]
          ring
