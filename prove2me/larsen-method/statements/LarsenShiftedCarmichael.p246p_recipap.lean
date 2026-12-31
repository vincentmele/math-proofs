import Mathlib

namespace LarsenShiftedCarmichael

theorem p246p_recipap :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T → ∀ z w : ℝ, (2 : ℝ) ^ (2 * T + 2) ≤ z → z ≤ w →
      ∑ ℓ ∈ (Finset.range (⌊w⌋₊ + 1)).filter
          (fun ℓ : ℕ => ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD 2 ^ T]), (1 : ℝ) / ℓ ≤
        C / 2 ^ T * (Real.log (Real.log w / Real.log z) + 1) := by
  sorry

end LarsenShiftedCarmichael
