import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_divisor_bound
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem divisor_bound :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      (n.divisors.card : ℝ) ≤ Real.exp (C * Real.log n / Real.log (Real.log n)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_divisor_bound

end ABCarmichael
