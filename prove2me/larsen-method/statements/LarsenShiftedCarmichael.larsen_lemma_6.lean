import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem larsen_lemma_6 :
    ∃ c : ℝ, 0 < c ∧ ∃ s : ℕ → ℕ,
      (∀ A : ℝ, ∀ᶠ x : ℕ in Filter.atTop, Real.log x ^ A < (s x : ℝ)) ∧
      ∀ x : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log x))) (Real.sqrt x) x (s x)
          (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log x)) := by
  sorry

end LarsenShiftedCarmichael
