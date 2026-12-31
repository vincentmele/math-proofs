import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem ab_compat_one_one (m : ℕ) (hm : 0 < m) (r : ℤ) : IsABCompatible 1 1 r m ↔ IsCompatible r m := by
  sorry

end LarsenShiftedCarmichael
