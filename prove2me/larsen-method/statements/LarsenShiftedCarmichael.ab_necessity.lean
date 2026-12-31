import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem ab_necessity (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ) (n : ℕ)
    (hn : ABCarmichael.IsABCarmichael a b n) (hnb : Int.gcd n b = 1) (hnr : (n : ℤ) ≡ r [ZMOD m]) :
    IsABCompatible a b r m := by
  sorry

end LarsenShiftedCarmichael
