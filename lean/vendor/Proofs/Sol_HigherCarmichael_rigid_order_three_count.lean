/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.rigid_order_three_count`, Prove2Me theorem dc39d492-726b-55b4-851f-ff49d0cb99ff
  https://prove2.me/theorems/dc39d492-726b-55b4-851f-ff49d0cb99ff
Submission 05e5e51c-0c45-4dc7-9ea4-76f4e1d6951d by vincentmele,
  submitted 2026-12-24 17:38 UTC, accepted 2026-12-24 17:39 UTC.
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_rigid_order_three_count`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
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
