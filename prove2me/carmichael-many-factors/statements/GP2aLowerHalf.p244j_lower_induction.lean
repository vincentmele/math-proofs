import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244j_lower_induction (θ₀ δ' : ℝ) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < 1) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    ∃ B y₀ : ℝ, 0 < B ∧ ∀ y t : ℝ, y₀ ≤ y → 1 ≤ t →
      3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) →
      t * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * (Real.log t / Real.log y) *
        Real.log (Real.log t / Real.log y) + B * (Real.log t / Real.log y))) ≤ (PsiStar t y : ℝ) := by
  sorry

end GP2aLowerHalf
