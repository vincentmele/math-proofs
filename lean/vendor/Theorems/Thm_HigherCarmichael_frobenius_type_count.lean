/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.frobenius_type_count`, Prove2Me theorem dff55529-cb15-5b19-8241-ddbb194f5622
  https://prove2.me/theorems/dff55529-cb15-5b19-8241-ddbb194f5622
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Proof used: accepted submission 0770393a-08db-4c1b-b199-509001e85ea6 by vincentmele,
  submitted 2026-12-24 17:35 UTC, accepted 2026-12-24 17:36 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_frobenius_type_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_frobenius_type_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_frobenius_type_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem frobenius_type_count (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyQuartic72 σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | IsFrobeniusType n ∧ ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧
          ¬ IsRigidCarmichael 3 n ∧ ShuniaWilliams.IsWilliamsNumber n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by p2m_close @P2MRelease.sol_HigherCarmichael_frobenius_type_count

end HigherCarmichael
