import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_shifted_r1 : ∃ t₂ : ℝ, 2 ≤ t₂ ∧ ∀ U' : ℝ, 1 ≤ U' → ∃ C₀ K : ℝ, 0 < C₀ ∧ ∀ t : ℝ, t₂ ≤ t →
    CondR1 (shiftedSeq t) {p : ℕ | 5 ≤ p} omegaShifted (li t / 2) 2 (1 / 2) U' C₀ K := by
  sorry

end L2MinusVanishing
