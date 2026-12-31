import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246c_card_chars (T q : ℕ) (hq : Odd q) :
    (chars2T T q).card ≤ 2 ^ (T * q.primeFactors.card) := by
  sorry

end LarsenShiftedCarmichael
