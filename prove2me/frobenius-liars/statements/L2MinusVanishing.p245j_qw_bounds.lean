import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_p245j_ap_window

namespace L2MinusVanishing

theorem p245j_qw_bounds :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w →
      (qw w).Prime ∧ qw w % 40 = 21 ∧ w < (qw w : ℝ) ∧ (qw w : ℝ) ≤ 2 * w := by
  sorry

end L2MinusVanishing
