import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem carmichael_upper_bound :
    (∀ I : Set ℝ, IsCompact I → I ⊆ Set.Ioo 0 1 → ∀ ε : ℝ, 0 < ε →
      ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
        carmichaelCount k x ≤ x ^ (2 / (3 - nu k x) + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c x₀ : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, 3 ≤ k →
      (k : ℝ) ≤ Real.log x ^ c → carmichaelCount k x ≤ x ^ (2 / 3 + ε)) := by
  sorry

end GP2aLowerHalf
