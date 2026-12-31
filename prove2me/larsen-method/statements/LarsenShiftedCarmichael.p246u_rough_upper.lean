import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_rough_upper (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun n => x ^ ι < (n.minFac : ℝ)).card : ℝ) ≤ C * x / Real.log x := by
  sorry

end LarsenShiftedCarmichael
