import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_rational_korselt
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem rational_korselt (hGRH : GRHStatement) (α : ℚ) (hnum : α.num ≠ 0) (hden : 2 ≤ α.den)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
      ({N : ℕ | Squarefree N ∧ ¬ N.Prime ∧ IsKorseltNumber α N ∧
        Nat.Coprime N (α.num * α.den).natAbs ∧ (N : ℝ) ≤ T}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_rational_korselt

end ABCarmichael
