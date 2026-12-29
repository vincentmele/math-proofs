import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245j_li_bounds :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      li t ≤ t / Real.log t * (1 + 1000 / Real.log t) ∧ Real.sqrt t ≤ li t / 2 := by
  sorry

end L2MinusVanishing
