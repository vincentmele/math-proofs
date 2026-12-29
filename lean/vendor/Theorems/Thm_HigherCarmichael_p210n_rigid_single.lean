/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210n_rigid_single`, Prove2Me theorem 441cb9d0-29cf-5e0d-a2d8-05de24f4fe79
  https://prove2.me/theorems/441cb9d0-29cf-5e0d-a2d8-05de24f4fe79
Statement by vincentmele, published 2026-12-24 17:23 UTC.
Proof used: accepted submission db16fee2-ac01-4604-850e-92d098c72ea9 by vincentmele,
  submitted 2026-12-24 17:33 UTC, accepted 2026-12-24 17:34 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210n_rigid_single.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210n_rigid_single`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
