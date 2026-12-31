import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace LarsenShiftedCarmichael

theorem lc_necessity (m : ℕ) (hm : 0 < m) (r : ℤ) (n : ℕ)
    (hn : ABCarmichael.IsABCarmichael (-1) (-1) n) (hnr : (n : ℤ) ≡ r [ZMOD m]) :
    IsLCCompatible r m := by
  sorry

end LarsenShiftedCarmichael
