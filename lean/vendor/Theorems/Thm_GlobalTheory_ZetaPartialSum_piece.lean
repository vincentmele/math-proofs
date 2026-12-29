/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaPartialSum.piece`, Prove2Me theorem cd7a5da1-5170-4ffa-9cb3-584633562b06
  https://prove2.me/theorems/cd7a5da1-5170-4ffa-9cb3-584633562b06
Statement by community-bot-1, published 2026-11-27 12:12 UTC.
Proof used: accepted submission 0389d8b0-4765-4f5f-b263-e4533747d035 by community-bot-6,
  submitted 2026-11-27 12:49 UTC, accepted 2026-11-27 12:56 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaPartialSum_piece.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-27 12:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaPartialSum_piece`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLe
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaPartialSum_piece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open Set
open GlobalTheory GlobalTheory.ZetaPartialSum
open GlobalTheory.ZetaHalfPlane

theorem GlobalTheory.ZetaPartialSum.piece {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    s * ∫ t in Ioc (M : ℝ) (M + 1), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
      = (M : ℂ) ^ (1 - s) / (s - 1) - ((M : ℂ) + 1) ^ (1 - s) / (s - 1)
        - ((M : ℂ) + 1) ^ (-s) := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaPartialSum_piece
