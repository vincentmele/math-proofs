import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_rel
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_rel (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (X : ℝ) (hX : 0 < X)
    (hbig : (c : ℝ) * X + |(a : ℝ)| < (0.55 * X) ^ 2) (hcX : (c : ℝ) < 0.55 * X)
    (haX : |(a : ℝ)| < 0.55 * X) (q : ℕ) (hq : q.Prime) (hq1 : 0.55 * X < q)
    (hq2 : (q : ℝ) < 0.95 * X) (S : Set ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ 0.55 * X < r ∧ (r : ℝ) < 0.95 * X ∧
      (((r : ℤ) ∣ (c : ℤ) * q - a) ∨ ((q : ℤ) ∣ (c : ℤ) * r - a))) :
    S.ncard ≤ 2 := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_rel

end ABCarmichael
