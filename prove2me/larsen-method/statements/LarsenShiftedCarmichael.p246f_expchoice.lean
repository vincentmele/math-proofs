import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_expchoice (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) :
    (1 : ℝ) / 108 - ι ≤ (1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) := by
  sorry

end LarsenShiftedCarmichael
