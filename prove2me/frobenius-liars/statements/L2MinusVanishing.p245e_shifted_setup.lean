import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_shifted_setup :
    VanishesOff {p : ℕ | 5 ≤ p} omegaShifted ∧ Omega1 omegaShifted 2 ∧
      (∀ t z : ℝ, siftedCount (shiftedSeq t) {p : ℕ | 5 ≤ p} z = Ssifted t z) ∧
      (∀ z : ℝ, sieveW omegaShifted z = Vprod z) := by
  sorry

end L2MinusVanishing
