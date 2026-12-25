import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_primeCounting_le
open Real Filter
open scoped Topology

namespace ACarmichael

theorem primeCounting_le : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
    (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ C * y / Real.log y := by
  p2m_close @P2MRelease.sol_ACarmichael_primeCounting_le

end ACarmichael
