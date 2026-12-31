import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem erdos_coprime_products_plus (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, Odd Q ∧ Squarefree Q ∧ Nat.Coprime Q (∏ p ∈ Q.primeFactors, (p + 1)) ∧
      (Nat.totient Q : ℝ) / Q < ε := by
  sorry

end LarsenShiftedCarmichael
