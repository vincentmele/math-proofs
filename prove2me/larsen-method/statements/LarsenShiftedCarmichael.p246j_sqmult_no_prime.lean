import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq

namespace LarsenShiftedCarmichael

theorem p246j_sqmult_no_prime (s : ℤ) (hs : Odd s) (r : ℕ) (hr : r.Prime) :
    ¬ SquareMultiplier 1 (-3 * s ^ 2) r := by
  sorry

end LarsenShiftedCarmichael
