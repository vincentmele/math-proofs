import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem carmichael_one_supply (hGRH : ABCarmichael.GRHStatement) (B : ℝ) (hB : 2 < B) (hVS : VS B)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 - 1 / B) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (1 - 1 / B - ε) ≤ carmichaelCount k x := by
  sorry

end GP2aLowerHalf
