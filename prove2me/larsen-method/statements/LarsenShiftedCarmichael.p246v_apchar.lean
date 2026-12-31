import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246v_apchar (q : ℕ) (hq : 1 ≤ q) (X : ℝ) (hX : 1 ≤ X) :
    apError X q ≤
      2 * ((1 / (Nat.totient q : ℝ)) *
          (∑ χ : DirichletCharacter ℂ q, ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖) +
        2 * Real.log q + 2 * Real.sqrt X * Real.log X) := by
  sorry

end LarsenShiftedCarmichael
