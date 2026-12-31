import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Definitions.Def_LarsenShiftedCarmichaelLC
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem ab_count_specialise (a b : ℤ) (hb : Odd b) (m : ℕ) (r : ℤ) (x : ℝ) :
    (abCountAP a b 0 1 x : ℝ) = ABCarmichael.countPrimeTo a b (2 * b) x ∧
    abCountAP 1 1 r m x = carmichaelCountAP r m x ∧ abCountAP (-1) (-1) r m x = lcCountAP r m x := by
  sorry

end LarsenShiftedCarmichael
