import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_frobenius_type_seven_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem frobenius_type_seven_count (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyQuartic504 σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | IsFrobeniusType n ∧ ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧
          ¬ IsRigidCarmichael 3 n ∧ ShuniaWilliams.IsWilliamsNumber n ∧
          (∀ p ∈ n.primeFactors, p % 7 = 2) ∧ n % 7 = 2 ∧ IsAgrawalCounterexample 7 n ∧
          (n : ℝ) ≤ T}.ncard : ℝ) := by p2m_close @P2MRelease.sol_HigherCarmichael_frobenius_type_seven_count

end HigherCarmichael
