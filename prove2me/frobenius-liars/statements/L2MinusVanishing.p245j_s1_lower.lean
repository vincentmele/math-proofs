import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_8_rankin_lower

namespace L2MinusVanishing

open Classical in
theorem p245j_s1_lower :
    ∃ y₀ : ℝ, ∀ (w X : ℝ) (p₁ : ℕ), 5 ≤ w → p₁ ∈ PwSet w → p₁ % 4 = 3 → y₀ ≤ X / p₁ →
      (1 / 2 : ℝ) * ∏ p ∈ (Finset.Icc 1 ⌊(X / p₁) ^ (1 / 6 : ℝ)⌋₊).filter (fun p : ℕ => p ∈ PwSet w),
          (1 - 1 / (p : ℝ))⁻¹ ≤
        (1 + p₁) * ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ => m ∈ genBy (PwSet w) ∧ m % 4 = 1),
          (1 : ℝ) / m := by
  sorry

end L2MinusVanishing
