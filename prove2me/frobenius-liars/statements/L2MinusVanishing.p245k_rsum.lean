import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_10_chernoff

namespace L2MinusVanishing

open Classical in
theorem p245k_rsum : ∃ w₁ : ℝ, ∀ (Y w δ c : ℝ), 5 ≤ Y → w₁ ≤ w → w ≤ Y → 0 < δ → δ < 1 → 0 ≤ c →
    ∑ R ∈ (primesIcc5 Y).powerset, rhoR Y R * Real.exp (-(1 / 2) * VR R * c) ≤
      Real.exp (-(1 / 2) * (1 - δ) * VR (primesIcc5 w) * c) + Real.exp (1 - δ * w) := by
  sorry

end L2MinusVanishing
