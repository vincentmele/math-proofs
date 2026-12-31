import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246v_dyadic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q X₀ X₁ : ℝ, 2 ≤ X₀ → X₀ ≤ X₁ → Q ^ 6 ≤ X₀ →
      vaughanSum Q 0 X₁ 0 (fun X' => 1 / max X' X₀) ≤
        C * (1 + Real.log (X₁ / X₀)) * Real.log X₁ ^ 4 := by
  sorry

end LarsenShiftedCarmichael
