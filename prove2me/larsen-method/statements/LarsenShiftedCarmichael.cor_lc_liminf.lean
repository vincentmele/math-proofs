import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem cor_lc_liminf (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (Nat.totient n : ℝ) / n < ε}.Infinite := by
  sorry

end LarsenShiftedCarmichael
