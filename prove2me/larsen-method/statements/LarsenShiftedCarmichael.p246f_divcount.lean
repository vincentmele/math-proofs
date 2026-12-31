import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_divcount (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (w : ℕ) (hw : 1 ≤ w) (hwQ : w ≤ Q.card) :
    ((Q.card : ℝ) / w) ^ w ≤
      (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
