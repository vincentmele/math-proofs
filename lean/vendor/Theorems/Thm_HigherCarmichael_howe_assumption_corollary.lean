import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_howe_assumption_corollary
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem howe_assumption_corollary (hGRH : ABCarmichael.GRHStatement) (u v : ℝ) (hv : 1 < v)
    (hvu : v < u) (h1 : 1 / 2 < v / u - 1 / v) (h2 : 2 < 3 * v / u - 1 / v)
    (hA : ∀ᶠ y : ℝ in atTop, y ^ v ≤
      ({q : ℕ | q.Prime ∧ (q : ℝ) < y ^ u ∧
        ∀ ℓ ∈ ((q ^ 2 - 1) * (q ^ 2 + q + 1) : ℕ).primeFactors, (ℓ : ℝ) ≤ y}.ncard : ℝ)) :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ IsRigidCarmichael 3 n := by p2m_close @P2MRelease.sol_HigherCarmichael_howe_assumption_corollary

end HigherCarmichael
