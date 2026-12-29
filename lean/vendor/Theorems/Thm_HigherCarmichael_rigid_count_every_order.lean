/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.rigid_count_every_order`, Prove2Me theorem 78579370-2fc9-5bb0-ac32-9c183d05c44d
  https://prove2.me/theorems/78579370-2fc9-5bb0-ac32-9c183d05c44d
Statement by vincentmele, published 2026-12-24 16:25 UTC.
Proof used: accepted submission fe8db3a5-5ae0-4751-a92d-b53d06a1bd26 by vincentmele,
  submitted 2026-12-24 17:35 UTC, accepted 2026-12-24 17:36 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_rigid_count_every_order.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_rigid_count_every_order`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_rigid_count_every_order
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem rigid_count_every_order (m : ℕ) (hm : 1 ≤ m) (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyOrder m σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | IsRigidCarmichael m n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by p2m_close @P2MRelease.sol_HigherCarmichael_rigid_count_every_order

end HigherCarmichael
