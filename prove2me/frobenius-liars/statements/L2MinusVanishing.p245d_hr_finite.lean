import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245d_hr_finite (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b < 128) :
    ∑ p ∈ (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p), Real.log p / p ≤
      Real.log b - Real.log a + 3 / 5 := by
  sorry

end L2MinusVanishing
