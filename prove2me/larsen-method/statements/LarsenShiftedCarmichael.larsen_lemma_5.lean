import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem larsen_lemma_5 (A : ℝ) (hA : 0 < A) :
    ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      vaughanSum (Real.log x ^ A) 0 x 0 (fun _ => 1) ≤ C * x / Real.log x ^ A := by
  sorry

end LarsenShiftedCarmichael
