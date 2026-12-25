import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_lcm_smooth_bound
open Real Filter
open scoped Topology

namespace ACarmichael

theorem lcm_smooth_bound (S : Finset ℕ) (u : ℕ → ℕ) (y B : ℝ) (hy : 0 ≤ y) (hB : 1 ≤ B)
    (hu : ∀ s ∈ S, u s ≠ 0 ∧ (u s : ℝ) ≤ B ∧ ∀ q ∈ (u s).primeFactors, (q : ℝ) ≤ y) :
    Real.log (S.lcm u : ℕ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log B := by
  p2m_close @P2MRelease.sol_ACarmichael_lcm_smooth_bound

end ACarmichael
