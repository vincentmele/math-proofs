import Mathlib

namespace LarsenShiftedCarmichael

theorem p246o_riesz_bound :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n)| ≤
          B * x ^ 2 * Real.exp (-b * Real.sqrt (Real.log x)) := by
  sorry

end LarsenShiftedCarmichael
