import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246p_bad :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ Y₀ : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ a : ℤ, (a = 1 ∨ a = -1) →
      ∀ (N : ℕ) (c : ℤ) (y : ℝ), 0 < N → Y₀ ≤ y → Int.gcd c N = 1 → Int.gcd (c - a) N = 1 →
      (∀ q ∈ N.primeFactors, y ^ ((1 : ℝ) / 100) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y) →
      ∀ᶠ n : ℕ in Filter.atTop,
        ({p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ ¬ InTT T (halfShift a p) ∧
            (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
            (p : ℤ) ≡ c [ZMOD N]}.ncard : ℝ) ≤
          C₂ / 2 ^ T * (n / (N * Real.log n ^ 2)) := by
  sorry

end LarsenShiftedCarmichael
