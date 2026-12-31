import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem erdos_coprime_products (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, Odd Q ∧ Squarefree Q ∧ Nat.Coprime Q (Nat.totient Q) ∧ (Nat.totient Q : ℝ) / Q < ε := by
  sorry

end LarsenShiftedCarmichael
