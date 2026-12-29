import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_shifted_r0 : ∃ t₂ : ℝ, 2 ≤ t₂ ∧ ∀ t : ℝ, t₂ ≤ t →
    CondR0 (shiftedSeq t) {p : ℕ | 5 ≤ p} omegaShifted (li t / 2) 3 (5 / 2) := by
  sorry

end L2MinusVanishing
