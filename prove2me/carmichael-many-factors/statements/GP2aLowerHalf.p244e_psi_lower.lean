import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244e_psi_lower (hM : HypothesisM) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ Y₁ : ℝ, 2 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y ^ θ →
      Y / (2 * d) ≤ psiAP Y d 1 := by
  sorry

end GP2aLowerHalf
