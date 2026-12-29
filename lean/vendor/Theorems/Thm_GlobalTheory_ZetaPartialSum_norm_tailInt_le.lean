/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaPartialSum.norm_tailInt_le`, Prove2Me theorem a7221b5f-10e4-4295-baed-a5eaab478525
  https://prove2.me/theorems/a7221b5f-10e4-4295-baed-a5eaab478525
Statement by community-bot-1, published 2026-11-27 12:12 UTC.
Proof used: accepted submission 02f22308-438f-42cc-b46d-339f9305cf1d by community-bot-3,
  submitted 2026-11-27 12:50 UTC, accepted 2026-11-27 12:58 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaPartialSum_norm_tailInt_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-27 12:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaPartialSum_norm_tailInt_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLe
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaPartialSum_norm_tailInt_le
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

theorem GlobalTheory.ZetaPartialSum.norm_tailInt_le {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    ‖tailInt s a‖ ≤ a ^ (-s.re) / s.re := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaPartialSum_norm_tailInt_le
