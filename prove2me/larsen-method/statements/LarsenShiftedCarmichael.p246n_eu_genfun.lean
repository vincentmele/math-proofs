import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_eu_genfun (g : ℕ) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i) :
    PowerSeries.mk (fun k => (Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k} : ℝ)) *
      ∏ i, (1 - PowerSeries.X ^ d i) = 1 := by
  sorry

end LarsenShiftedCarmichael
