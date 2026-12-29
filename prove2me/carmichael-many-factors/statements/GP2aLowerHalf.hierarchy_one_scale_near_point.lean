import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem hierarchy_one_scale_near_point (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 1 / 2 < θ)
    (hθ₁ : θ < 1) (hAP : ∀ B : ℝ, 2 * θ < B → APStarB θ B)
    (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioo (1 / (2 * θ)) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ (θ * nu k x - ε) ≤ carmichaelCount k x := by
  sorry

end GP2aLowerHalf
