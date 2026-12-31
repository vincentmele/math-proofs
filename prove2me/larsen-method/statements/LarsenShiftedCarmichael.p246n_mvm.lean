import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_mvm (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hM : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      A * y * Real.exp (-c * Real.sqrt (Real.log y))) :
    ∃ A' c' : ℝ, 0 < A' ∧ 0 < c' ∧ ∀ y : ℝ, 2 ≤ y →
      |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d| ≤
        A' * Real.exp (-c' * Real.sqrt (Real.log y)) := by
  sorry

end LarsenShiftedCarmichael
