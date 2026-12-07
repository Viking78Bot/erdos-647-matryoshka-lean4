import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1
import Mathlib

/-!
# Double-counting interval charge bound for `Erdos647.erdos_647.R1.H2.R1.H1`

Each element `n ∈ B ⊆ Icc L U` charged to a predecessor `m ≤ U` satisfying `m + T < n` and
`n + 2 < m + σ 0 m` belongs to `Icc (max L (m + T + 1)) (min U (m + σ 0 m - 3))`. Taking the
union over `m ∈ range (U + 1)` yields the desired cardinality bound.
-/

open scoped BigOperators
open ArithmeticFunction.sigma Finset

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1.H1 := by
  intro L U T B hB hcharge
  let box : ℕ → Finset ℕ := fun m => Icc (max L (m + T + 1)) (min U (m + σ 0 m - 3))
  have hsub : B ⊆ (range (U + 1)).biUnion box := by
    intro n hn
    obtain ⟨hLn, hnU⟩ := mem_Icc.mp (hB hn)
    obtain ⟨m, hmU, hTn, hsig⟩ := hcharge n hn
    refine mem_biUnion.mpr ⟨m, mem_range.mpr (by omega), mem_Icc.mpr ?_⟩
    omega
  calc
    B.card ≤ ((range (U + 1)).biUnion box).card := card_le_card hsub
    _ ≤ ∑ m ∈ range (U + 1), (box m).card := card_biUnion_le
    _ = ∑ m ∈ range (U + 1), (min U (m + σ 0 m - 3) + 1 - max L (m + T + 1)) := by
      refine sum_congr rfl (fun m _ => ?_)
      exact Nat.card_Icc _ _
