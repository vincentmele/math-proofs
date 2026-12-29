import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

open Classical in
theorem lemma_4_10_chernoff :
    ∃ w₁ : ℝ, ∀ (Y w δ : ℝ), 5 ≤ Y → w₁ ≤ w → w ≤ Y → 0 < δ → δ < 1 →
      ∑ R ∈ (primesIcc5 Y).powerset, (if VR R < (1 - δ) * VR (primesIcc5 w) then rhoR Y R else 0) ≤
        Real.exp (1 - δ * w) := by
  sorry

end L2MinusVanishing
