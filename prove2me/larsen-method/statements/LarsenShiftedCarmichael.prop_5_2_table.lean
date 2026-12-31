import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem prop_5_2_table :
    (∀ t ∈ multiplierTable, AdmissibleMultiplier t.1 t.2.1 t.2.2) ∧
    (∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → |b| ≤ 1000 → ∃ P : ℕ, (a, b, P) ∈ multiplierTable) := by
  sorry

end LarsenShiftedCarmichael
