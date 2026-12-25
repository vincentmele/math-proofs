import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_agrawal_count_every_r
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem agrawal_count_every_r (r c : ℕ) (hr : r.Prime) (hcr : c < r) (hc3 : c ^ 3 % r = 1)
    (hc1 : c ≠ 1) (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyCubicClass r c σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | Squarefree n ∧ (∀ p ∈ n.primeFactors, p % r = c) ∧ n % r = c ∧
          IsAgrawalCounterexample r n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by p2m_close @P2MRelease.sol_HigherCarmichael_agrawal_count_every_r

end HigherCarmichael
