/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.small_lambda_upper`, Prove2Me theorem e3cf9b60-ed7e-547d-964b-05ee68335ce5
  https://prove2.me/theorems/e3cf9b60-ed7e-547d-964b-05ee68335ce5
Statement by vincentmele, published 2026-12-27 02:26 UTC.
Proof used: accepted submission b9ce84d5-33f8-4fd4-a987-7a18961a6ca4 by vincentmele,
  submitted 2026-12-27 13:35 UTC, accepted 2026-12-27 13:38 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_small_lambda_upper.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_small_lambda_upper`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_small_lambda_upper

namespace GP2aLowerHalf

theorem small_lambda_upper (β : ℝ) (hβ : 0 < β)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      carmichaelCountFlat k x β ≤ x ^ (nu k x + β + ε) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_small_lambda_upper

end GP2aLowerHalf
