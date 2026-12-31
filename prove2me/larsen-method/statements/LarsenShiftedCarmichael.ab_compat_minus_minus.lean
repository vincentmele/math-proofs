import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem ab_compat_minus_minus (m : ℕ) (hm : 0 < m) (r : ℤ) :
    IsABCompatible (-1) (-1) r m ↔ IsLCCompatible r m := by
  sorry

end LarsenShiftedCarmichael
