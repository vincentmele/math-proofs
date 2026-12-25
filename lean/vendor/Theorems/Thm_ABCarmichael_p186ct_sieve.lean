import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186ct_sieve
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186ct_sieve (q : ℕ) (j : ℤ) (t z y : ℝ) (hq : 1 ≤ q)
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hy : 1 < y) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log y) + 2 * y * (1 + Real.log y) ^ 3 +
        Real.sqrt y := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186ct_sieve

end ABCarmichael
