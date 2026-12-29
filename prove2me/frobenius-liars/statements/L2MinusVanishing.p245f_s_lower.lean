import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245f_s_lower (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ Λ : ℝ, ∀ w t : ℝ, Λ ≤ w → Real.exp (w ^ 2) ≤ t →
      (1 - δ) ^ 2 * (t / (2 * Real.log t)) * Vprod (Real.exp w) ≤ (Ssifted t (Real.exp w) : ℝ) := by
  sorry

end L2MinusVanishing
