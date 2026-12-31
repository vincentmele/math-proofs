import Mathlib

namespace LarsenShiftedCarmichael

theorem p246o_mobius_bound :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ y : ℝ, 2 ≤ y →
        |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
          A * y * Real.exp (-c * Real.sqrt (Real.log y)) := by
  sorry

end LarsenShiftedCarmichael
