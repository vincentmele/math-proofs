import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246p_heart :
    ∃ (T₀ : ℕ) (Y₀ : ℝ), ∀ T : ℕ, T₀ ≤ T → ∀ a : ℤ, (a = 1 ∨ a = -1) →
      ∀ (N : ℕ) (c : ℤ) (y : ℝ), 0 < N → Y₀ ≤ y → Int.gcd c N = 1 → Int.gcd (c - a) N = 1 →
      (∀ q ∈ N.primeFactors, y ^ ((1 : ℝ) / 100) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ (1 - ε) ≤
          ({p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ InTT T (halfShift a p) ∧
              (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
              (p : ℤ) ≡ c [ZMOD N]}.ncard : ℝ) := by
  sorry

end LarsenShiftedCarmichael
