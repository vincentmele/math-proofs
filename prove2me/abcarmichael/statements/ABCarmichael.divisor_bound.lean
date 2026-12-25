import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem divisor_bound :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      (n.divisors.card : ℝ) ≤ Real.exp (C * Real.log n / Real.log (Real.log n)) := by
  sorry

end ABCarmichael
