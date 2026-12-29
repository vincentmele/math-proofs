import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

theorem lemma_4_9_rankin_upper :
    ∃ z₀ : ℝ, ∀ (z Y : ℝ) (N : ℕ), z₀ ≤ z → z ≤ Y →
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => Y < d ∧ (Pplus d : ℝ) ≤ z), (1 : ℝ) / d ≤
        200 * Real.exp (-(Real.log Y / Real.log z)) * Real.log z := by
  sorry

end L2MinusVanishing
