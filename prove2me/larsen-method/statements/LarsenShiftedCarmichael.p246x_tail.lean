import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_tail {ι : Type} (P S : Finset ι) (J m : ℕ) (hmJ : m ≤ J) :
    (((P.powersetCard J).filter fun P₀ => (P₀ ∩ S).card < m).card : ℝ) ≤
      (J.choose m : ℝ) * (((P \ S).card : ℝ) / P.card) ^ (J - m) * ((P.powersetCard J).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
