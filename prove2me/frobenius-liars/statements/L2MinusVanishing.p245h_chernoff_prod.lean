import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

theorem p245h_chernoff_prod :
    ∃ w₁ : ℝ, ∀ (Y w : ℝ), w₁ ≤ w → w ≤ Y →
      ∏ ℓ ∈ primesIcc5 Y, (1 + (((1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) - 1) / ℓ)) ≤
        Real.exp 1 * VR (primesIcc5 w) ^ (-w) := by
  sorry

end L2MinusVanishing
