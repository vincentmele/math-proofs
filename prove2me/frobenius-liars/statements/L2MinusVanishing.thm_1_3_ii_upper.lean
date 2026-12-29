import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem thm_1_3_ii_upper :
    (∀ c : ℝ, c < kappa0 / 2 → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (V1count x : ℝ) ≤ C * x * Real.exp (-c * Real.log (Real.log x) ^ (1 / 3 : ℝ))) ∧
    (∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (V1count x : ℝ) ≤ C * x * Real.exp (-(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ))) := by
  sorry

end L2MinusVanishing
