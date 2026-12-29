import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

open Classical in
theorem lemma_4_8_rankin_lower :
    ∃ y₀ : ℝ, ∀ (P : Set ℕ) (y : ℝ), (∀ p ∈ P, p.Prime) → y₀ ≤ y →
      (1 / 2 : ℝ) * ∏ p ∈ (Finset.Icc 1 ⌊y ^ (1 / 6 : ℝ)⌋₊).filter (fun p : ℕ => p ∈ P), (1 - 1 / (p : ℝ))⁻¹ ≤
        ∑ m ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m ∈ genBy P), (1 : ℝ) / m := by
  sorry

end L2MinusVanishing
