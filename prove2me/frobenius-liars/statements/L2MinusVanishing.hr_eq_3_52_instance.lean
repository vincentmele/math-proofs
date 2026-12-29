import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem hr_eq_3_52_instance (t : ℝ) (ht : 2 ≤ t) (d : ℕ) (hd : Squarefree d) (hd6 : Nat.Coprime d 6) :
    |sieveRem (shiftedSeq t) omegaShifted (li t / 2) d| ≤
      (2 : ℝ) ^ d.primeFactors.card * (Ebv t (4 * d) + 1) := by
  sorry

end L2MinusVanishing
