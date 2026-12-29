import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem carmichael_below_half (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioc (1 / 3) (1 / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ ((3 * nu k x - 1) / (2 * nu k x) - ε) ≤ carmichaelCount k x := by
  sorry

end GP2aLowerHalf
