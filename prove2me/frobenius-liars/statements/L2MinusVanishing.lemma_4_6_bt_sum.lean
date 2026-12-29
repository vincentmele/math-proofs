import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem lemma_4_6_bt_sum (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (y : ℝ) (hy : 3 ≤ y) :
    ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), (1 : ℝ) / p ≤
      12 * (2 + Real.log ℓ + Real.log (Real.log y)) / ((ℓ : ℝ) - 1) := by
  sorry

end L2MinusVanishing
