import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_7_3_dyadic {α : Type*} (Ω : Finset α) (v : α → ℝ)
    (hv : ∀ ω ∈ Ω, 0 ≤ v ω ∧ v ω ≤ 1 / 2) (V : ℝ) (hVdef : V = (∑ ω ∈ Ω, v ω ^ 2) / Ω.card)
    (hV : 0 < V) (J : ℕ) (hJ : J = ⌈Real.logb 4 (2 / V)⌉₊) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧
      V / (16 * (J : ℝ) ^ 2) ≤
        ((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) / Ω.card * (((1 : ℝ) / 2) ^ j) ^ 2 := by
  sorry

end LarsenShiftedCarmichael
