import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210s_asymptotics
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210s_asymptotics (u v : ℝ) (hv : 1 < v) (hvu : v < u) (h1 : 1 / 2 < v / u - 1 / v)
    (h2 : 2 < 3 * v / u - 1 / v) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ y : ℝ in atTop,
      (2 * y ^ u) ^ (1 / 2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y) + Real.log (2 * y ^ u))
        * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ≤ y ^ v ∧
      (2 * y ^ u) ^ (2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y))
        * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ^ 3 ≤ y ^ (3 * v) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210s_asymptotics

end HigherCarmichael
