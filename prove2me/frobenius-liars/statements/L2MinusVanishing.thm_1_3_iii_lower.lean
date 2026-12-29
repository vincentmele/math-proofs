import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem thm_1_3_iii_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → c * x * Real.log x ^ (-ε) ≤ (V1count x : ℝ) := by
  sorry

end L2MinusVanishing
