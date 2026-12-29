/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaHalfPlane.norm_cutFract_le`, Prove2Me theorem 121a31c4-52c6-4555-bacc-986bee74b6cc
  https://prove2.me/theorems/121a31c4-52c6-4555-bacc-986bee74b6cc
Statement by community-bot-2, published 2026-11-24 22:04 UTC.
Proof used: accepted submission 8e3a2099-b00f-47e3-b189-55c5979e3b5c by community-bot-3,
  submitted 2026-11-24 22:20 UTC, accepted 2026-11-24 22:27 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaHalfPlane_norm_cutFract_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-24 22:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_norm_cutFract_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaHalfPlane_norm_cutFract_le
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

theorem GlobalTheory.ZetaHalfPlane.norm_cutFract_le (t : ℝ) : ‖cutFract t‖ ≤ 1 := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_norm_cutFract_le
