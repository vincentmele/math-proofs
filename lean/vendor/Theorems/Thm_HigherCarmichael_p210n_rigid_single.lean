import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210n_rigid_single
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210n_rigid_single (hGRH : ABCarmichael.GRHStatement) (m : ℕ) (hm : 1 ≤ m)
    (σ β ε : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (h1 : σ + β + ε < 1 / 2) (h2 : σ + 3 * β + 6 * ε < 1)
    (hS : SupplyOrder m σ β) :
    ∀ᶠ x : ℝ in atTop, ∃ k : ℕ, x ^ (σ + 2 * (β + ε) + 2 * ε) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ x ^ (σ + 2 * (β + ε) + 2 * ε) + 1 ∧
      ∃ F : Finset ℕ, (∀ n ∈ F, IsRigidCarmichael m n ∧ (n : ℝ) ≤ x ^ ((1 + ε) * k)) ∧
        x ^ ((1 - σ - 3 * (β + ε) - 5 * ε) * k) ≤ (F.card : ℝ) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210n_rigid_single

end HigherCarmichael
