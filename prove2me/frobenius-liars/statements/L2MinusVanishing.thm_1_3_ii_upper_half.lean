import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem thm_1_3_ii_upper_half (δ : ℝ) (hδ : 0 < δ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (V1count x : ℝ) ≤ x * Real.exp (-(1 - 2 * δ) * (kappa0 / 2) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) := by
  sorry

end L2MinusVanishing
