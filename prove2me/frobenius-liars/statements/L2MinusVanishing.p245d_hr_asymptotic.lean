import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245d_hr_asymptotic (a b : ℕ) (ha : 128 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p), Real.log p / p ≤
      Real.log b - Real.log a + 9 / 25 := by
  sorry

end L2MinusVanishing
