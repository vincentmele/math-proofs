import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem divisors_in_interval (b₁ b₂ ε : ℝ) (hb : 1 < b₁) (hbb : b₁ ≤ b₂) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ y : ℝ, 1 ≤ y →
      b₁ ≤ Real.log y / Real.log (Real.log T) → Real.log y / Real.log (Real.log T) ≤ b₂ →
        T ^ (1 - 1 / (Real.log y / Real.log (Real.log T)) - δ) ≤ ((divisorsIn (lcmUpTo y) T ε).card : ℝ) := by
  sorry

end GP2aLowerHalf
