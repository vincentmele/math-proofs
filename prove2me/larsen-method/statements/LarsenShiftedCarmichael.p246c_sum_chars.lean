import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246c_sum_chars (T q : ℕ) (hq : Odd q) (hT : ∀ ℓ ∈ q.primeFactors, ¬ ℓ ≡ 1 [MOD 2 ^ T])
    (g : ZMod q) (hg : IsUnit g) (hord : Even (orderOf g)) :
    ∑ χ ∈ chars2T T q, χ g = -1 := by
  sorry

end LarsenShiftedCarmichael
