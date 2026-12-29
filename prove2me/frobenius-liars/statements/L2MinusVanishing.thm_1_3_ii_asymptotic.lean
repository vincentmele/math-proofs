import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem thm_1_3_ii_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x * Real.exp (-(kappa0 / 2 + ε) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) ≤ (V1count x : ℝ) ∧
        (V1count x : ℝ) ≤ x * Real.exp (-(kappa0 / 2 - ε) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) := by
  sorry

end L2MinusVanishing
