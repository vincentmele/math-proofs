import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_count {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    ((s.powerset.filter fun T => T.card ≤ m).card : ℝ) ≤ ((s.card : ℝ) + 1) ^ m := by
  sorry

end LarsenShiftedCarmichael
