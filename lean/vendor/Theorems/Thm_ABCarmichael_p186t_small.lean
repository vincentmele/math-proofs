import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186t_small

namespace ABCarmichael

theorem p186t_small (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) (hz : z ≤ 200 * q) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186t_small

end ABCarmichael
