import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244g_par_hier (θ : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1) (ν₀ : ℝ)
    (hν₀ : ν₀ ∈ Set.Ioc (1 / (1 + 2 * θ)) (1 / (2 * θ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b μ ν' B₁ B₂ : ℝ, 0 < a ∧ a < ν₀ ∧ ν₀ < b ∧ b < 1 ∧ 2 < B₂ ∧ 1 / 2 < θ * (1 - 1 / B₂) ∧
      0 < μ ∧ μ < 1 ∧ 1 - a < μ ∧ μ * (1 - 1 / B₂) < ν' ∧ ν' < a ∧ ν' + μ / B₂ < 1 ∧
      μ / B₂ < 1 - b ∧ 1 < B₁ ∧ B₁ * (1 - a) < μ ∧
      θ + 1 / 2 - 1 / (2 * b) - ε / 2 < θ * (1 - 1 / B₁) := by
  sorry

end GP2aLowerHalf
