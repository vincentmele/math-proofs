import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244j_upper_induction (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ u₀ y₀ : ℝ, 1 ≤ u₀ ∧ ∀ y t : ℝ, y₀ ≤ y → 1 ≤ t → Real.log t / Real.log y ≤ y ^ ρ →
      (PsiSmooth t y : ℝ) ≤ t * Real.exp (u₀ * Real.log u₀) *
        Real.exp (-(Real.log t / Real.log y * Real.log (Real.log t / Real.log y))) := by
  sorry

end GP2aLowerHalf
