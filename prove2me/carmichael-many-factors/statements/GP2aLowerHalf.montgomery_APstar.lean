import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem montgomery_APstar (hM : HypothesisM) (θ B : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hB : max 1 (2 * θ) < B) : APStarB θ B := by
  sorry

end GP2aLowerHalf
