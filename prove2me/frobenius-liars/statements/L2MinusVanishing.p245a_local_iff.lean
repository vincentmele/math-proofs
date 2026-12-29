import Mathlib
import Definitions.Def_L2MinusVanishing
open Polynomial

namespace L2MinusVanishing

theorem p245a_local_iff (n p r : ℕ) (a b : ℤ) :
    LocalMinusTest n p r a b ↔
      (IsUnit (((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r)))) ∧ ¬ (p : ℤ) ∣ b ∧
        (X ^ 2 + C (a : ZMod (p ^ r)) * X + C (b : ZMod (p ^ r))) ∣ (X ^ n + X + C (a : ZMod (p ^ r)))) := by
  sorry

end L2MinusVanishing
