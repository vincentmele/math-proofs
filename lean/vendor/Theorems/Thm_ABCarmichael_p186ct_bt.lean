import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186ct_bt
open Real Filter
open scoped Topology

namespace ABCarmichael
theorem p186ct_bt (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + ε) * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186ct_bt
end ABCarmichael
