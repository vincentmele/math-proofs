import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem grh_alone_near_point (hGRH : ABCarmichael.GRHStatement) (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioo (1 / 2) 1)
    (ε : ℝ) (hε : 0 < ε) (β : ℝ) (hβ : 0 < β) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ (1 - 1 / (2 * nu k x) - ε) ≤ carmichaelCountFlat k x β := by
  sorry

end GP2aLowerHalf
