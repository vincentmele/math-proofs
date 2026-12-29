/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.small_lambda_lower_U`, Prove2Me theorem ad9a6ce7-e916-5709-b4b7-ba6443b44d23
  https://prove2.me/theorems/ad9a6ce7-e916-5709-b4b7-ba6443b44d23
Statement by vincentmele, published 2026-12-27 02:26 UTC.
Proof used: accepted submission 2fb00dd6-64d2-4cfe-a5b0-61f2ee567c34 by vincentmele,
  submitted 2026-12-27 13:42 UTC, accepted 2026-12-27 13:45 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_small_lambda_lower_U.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_small_lambda_lower_U`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_small_lambda_lower_U

namespace GP2aLowerHalf

theorem small_lambda_lower_U (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU) (β : ℝ) (hβ : 0 < β)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (nu k x - ε) ≤ carmichaelCountFlat k x β := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_small_lambda_lower_U

end GP2aLowerHalf
