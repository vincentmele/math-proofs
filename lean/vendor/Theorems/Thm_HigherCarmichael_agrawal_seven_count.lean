import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_agrawal_seven_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem agrawal_seven_count (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyCubic84 σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | Squarefree n ∧ (∀ p ∈ n.primeFactors, p % 7 = 2) ∧ n % 7 = 2 ∧
          IsAgrawalCounterexample 7 n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by p2m_close @P2MRelease.sol_HigherCarmichael_agrawal_seven_count

end HigherCarmichael
