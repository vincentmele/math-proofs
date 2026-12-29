/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.rigid_order_three_count`, Prove2Me theorem dc39d492-726b-55b4-851f-ff49d0cb99ff
  https://prove2.me/theorems/dc39d492-726b-55b4-851f-ff49d0cb99ff
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Proof used: accepted submission 05e5e51c-0c45-4dc7-9ea4-76f4e1d6951d by vincentmele,
  submitted 2026-12-24 17:38 UTC, accepted 2026-12-24 17:39 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_rigid_order_three_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_rigid_order_three_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_rigid_order_three_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem rigid_order_three_count (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyQuartic σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | IsRigidCarmichael 3 n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by p2m_close @P2MRelease.sol_HigherCarmichael_rigid_order_three_count

end HigherCarmichael
