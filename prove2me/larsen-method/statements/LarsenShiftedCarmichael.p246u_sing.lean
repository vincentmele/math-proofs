import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_sing :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) ≤ C * Real.log (Real.log n) := by
  sorry

end LarsenShiftedCarmichael
