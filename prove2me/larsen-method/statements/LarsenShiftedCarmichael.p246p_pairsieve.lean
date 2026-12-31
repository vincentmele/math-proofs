import Mathlib

namespace LarsenShiftedCarmichael

theorem p246p_pairsieve :
    ∃ B : ℝ, 0 < B ∧ ∀ (h M : ℕ) (a r : ℤ) (K₁ K₂ : ℕ) (z : ℝ),
      0 < h → 0 < M → (a = 1 ∨ a = -1) → K₁ ≤ K₂ →
      3 ≤ ((K₂ : ℝ) - K₁) / M → 2 ≤ z → z ≤ ((K₂ : ℝ) - K₁) / M →
      ({x : ℕ | K₁ ≤ x ∧ x < K₂ ∧ (x : ℤ) ≡ r [ZMOD M] ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < z → q ∉ (2 * h * M).primeFactors →
            ¬ (q : ℤ) ∣ (x : ℤ) * (h * x + a)}.ncard : ℝ) ≤
        B * (((K₂ : ℝ) - K₁) / M) *
          ∏ q ∈ (Finset.range ⌈z⌉₊).filter
              (fun q : ℕ => q.Prime ∧ (q : ℝ) < z ∧ q ∉ (2 * h * M).primeFactors),
            (1 - 2 / (q : ℝ)) := by
  sorry

end LarsenShiftedCarmichael
