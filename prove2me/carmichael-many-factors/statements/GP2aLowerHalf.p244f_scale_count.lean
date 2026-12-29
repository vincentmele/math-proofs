import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244f_scale_count (hGRH : ABCarmichael.GRHStatement) (θ B : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1)
    (hB : 1 < B) (hθB : 1 / 2 < θ * (1 - 1 / B)) (hAP : APStarB θ B) (a a' : ℝ) (ha : B - 1 < a)
    (haa' : a ≤ a') (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ R : ℕ, Real.log Y ^ a ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ a' →
      Y ^ ((θ * (1 - 1 / B) - ε) * (R : ℝ)) ≤ ((ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y R).ncard : ℝ) := by
  sorry

end GP2aLowerHalf
