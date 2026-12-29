import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem compactness_uniform (I : Set ℝ) (hI : IsCompact I) (f : ℝ → ℝ)
    (hloc : ∀ ν₀ ∈ I, ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ k : ℕ, nu k x ∈ Set.Ioo a b ∩ I → x ^ (f (nu k x) - ε) ≤ carmichaelCount k x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I → x ^ (f (nu k x) - ε) ≤ carmichaelCount k x := by
  sorry

end GP2aLowerHalf
