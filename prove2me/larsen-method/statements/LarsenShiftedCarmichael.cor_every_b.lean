import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem cor_every_b (a b : ℤ) (ha : a = 1 ∨ a = -1) :
    {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs}.Infinite ↔ Odd b := by
  sorry

end LarsenShiftedCarmichael
