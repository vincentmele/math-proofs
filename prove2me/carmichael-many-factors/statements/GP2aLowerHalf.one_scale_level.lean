import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem one_scale_level (hGRH : ABCarmichael.GRHStatement) (θ B : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1)
    (hB : 1 < B) (hθB : 1 / 2 < θ * (1 - 1 / B)) (hAP : APStarB θ B)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 - 1 / B) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (θ * (1 - 1 / B) - ε) ≤ carmichaelCount k x := by
  sorry

end GP2aLowerHalf
