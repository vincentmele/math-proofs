import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem carmichael_hierarchy (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1) :
    (APStar θ → ∀ I : Set ℝ, IsCompact I → I ⊆ Set.Ioo (1 / (1 + 2 * θ)) 1 → ∀ ε : ℝ, 0 < ε →
      ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
        x ^ (cTheta θ (nu k x) - ε) ≤ carmichaelCount k x) ∧
    ((∀ B : ℝ, 2 * θ < B → APStarB θ B) → ∀ I : Set ℝ, IsCompact I → I ⊆ Set.Ioo (1 / (2 * θ)) 1 →
      ∀ ε : ℝ, 0 < ε → ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
        x ^ (cTheta θ (nu k x) - ε) ≤ carmichaelCount k x) := by
  sorry

end GP2aLowerHalf
