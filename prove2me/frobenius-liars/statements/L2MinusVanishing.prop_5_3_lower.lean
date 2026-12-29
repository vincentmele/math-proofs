import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

open Filter Topology

theorem prop_5_3_lower :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∃ w₂ x₀ C'' : ℝ, ∀ x w : ℝ, x₀ ≤ x → w₂ ≤ w →
      w ≤ Real.log (Real.log x) → Real.log (Pw w) ≤ Real.log (Real.log x) / 2 →
        0 < (V1count x : ℝ) ∧
          Real.log (x / (V1count x : ℝ)) ≤
            (1 / 2) * VR (Qw w) * (1 + η w) * Real.log (Real.log x) + Real.log (Pw w) +
              C'' * Real.log w := by
  sorry

end L2MinusVanishing
