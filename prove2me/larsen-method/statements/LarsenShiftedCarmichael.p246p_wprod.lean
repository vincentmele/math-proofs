import Mathlib

namespace LarsenShiftedCarmichael

theorem p246p_wprod :
    ∃ C : ℝ, 0 < C ∧
      (∀ (z : ℝ) (E : Finset ℕ), 3 ≤ z →
        ∏ p ∈ (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧ p ∉ E),
            (1 - 2 / (p : ℝ)) ≤
          C * Real.exp (2 * ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p) / Real.log z ^ 2) ∧
      (∃ Y₁ : ℝ, ∀ y : ℝ, Y₁ ≤ y →
        ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 100) ≤ (p : ℝ)), (1 : ℝ) / p ≤ 7) := by
  sorry

end LarsenShiftedCarmichael
