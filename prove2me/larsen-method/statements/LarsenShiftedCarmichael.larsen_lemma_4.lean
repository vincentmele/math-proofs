import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem larsen_lemma_4 :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      vaughanSum (x ^ ((1 : ℝ) / 6)) 0 x 0 (fun _ => 1) ≤ C * x * Real.log x ^ 4 := by
  sorry

end LarsenShiftedCarmichael
