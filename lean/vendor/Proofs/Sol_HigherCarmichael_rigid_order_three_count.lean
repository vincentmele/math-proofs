import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_local_condition_order_three
import Theorems.Thm_HigherCarmichael_rigid_count_every_order
open Real Filter
open scoped Topology

namespace HigherCarmichael

private theorem p210n_supply_quartic (σ β : ℝ) (hS : SupplyQuartic σ β) : SupplyOrder 3 σ β := by
  intro ε hε
  filter_upwards [hS ε hε] with x hx
  refine hx.trans (le_of_eq ?_)
  congr 1
  unfold smoothPrimeCount
  congr 1
  ext p
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [(local_condition_order_three p h1).1.2]
    exact h5
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [← (local_condition_order_three p h1).1.2]
    exact h5

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_rigid_order_three_count (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyQuartic σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | IsRigidCarmichael 3 n ∧ (n : ℝ) ≤ T}.ncard : ℝ) :=
  rigid_count_every_order 3 (by norm_num) hGRH σ β hσ hβ h1 h2 (p210n_supply_quartic σ β hS) ε hε
