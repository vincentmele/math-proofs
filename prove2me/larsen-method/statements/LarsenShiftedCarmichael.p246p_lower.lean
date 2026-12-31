import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246p_lower :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ a : ℤ, (a = 1 ∨ a = -1) → ∀ (N : ℕ) (c : ℤ), 0 < N → Int.gcd c N = 1 →
      Int.gcd (c - a) N = 1 →
      ∀ᶠ n : ℕ in Filter.atTop,
        c₁ * (n / (Nat.totient N * Real.log n ^ 2)) ≤
          ({p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧
            (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
            (p : ℤ) ≡ c [ZMOD N]}.ncard : ℝ) := by
  sorry

end LarsenShiftedCarmichael
