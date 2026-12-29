import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245h_prime_sq_tail (w : ℝ) (hw : 3 ≤ w) (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ w < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      4 / (w * Real.log w) := by
  sorry

end L2MinusVanishing
