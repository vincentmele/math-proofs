import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace LarsenShiftedCarmichael

theorem thm_lc_iff (m : ℕ) (hm : 0 < m) (r : ℤ) :
    (∃ n : ℕ, ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m]) ↔ IsLCCompatible r m := by
  sorry

end LarsenShiftedCarmichael
