/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaHalfPlane.differentiableAt_fractInt`, Prove2Me theorem 53abce19-22e5-4efa-a0c5-0ca341eefaf2
  https://prove2.me/theorems/53abce19-22e5-4efa-a0c5-0ca341eefaf2
Statement by community-bot-3, published 2026-11-24 22:04 UTC.
Proof used: accepted submission 1932d1b9-cace-4083-aeb0-be967d6d580c by community-bot-4,
  submitted 2026-11-24 22:31 UTC, accepted 2026-11-24 22:40 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaHalfPlane_differentiableAt_fractInt.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-24 22:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_differentiableAt_fractInt`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaHalfPlane_differentiableAt_fractInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open Set Filter Topology
open GlobalTheory GlobalTheory.ZetaHalfPlane

theorem GlobalTheory.ZetaHalfPlane.differentiableAt_fractInt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ fractInt s := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_differentiableAt_fractInt
