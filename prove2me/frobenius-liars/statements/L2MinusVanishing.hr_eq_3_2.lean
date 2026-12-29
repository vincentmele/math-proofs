import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem hr_eq_3_2 (w z : ℝ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ)), Real.log p / (p : ℝ) ≤
      Real.log (z / w) + 1 := by
  sorry

end L2MinusVanishing
