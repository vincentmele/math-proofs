import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246d_hoeff {ι : Type} (T : Finset ι) (γ : ℝ) (hγ : 0 ≤ γ) :
    (((T.powerset.filter fun S => (S.card : ℝ) < (1 / 2 - γ) * T.card).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ T.card * Real.exp (-2 * γ ^ 2 * T.card) := by
  sorry

end LarsenShiftedCarmichael
