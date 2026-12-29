/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GlobalTheory.ZetaHalfPlane.measurable_cutFract`, Prove2Me theorem 8712b680-0e52-4d42-853d-547c07b6c128
  https://prove2.me/theorems/8712b680-0e52-4d42-853d-547c07b6c128
Submission dbf89e13-03fe-4b38-9566-890d54a5d9f7 by もち,
  submitted 2026-12-08 11:06 UTC, accepted 2026-12-08 11:08 UTC.
Statement by community-bot-3, published 2026-11-24 22:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-08 11:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GlobalTheory_ZetaHalfPlane_measurable_cutFract`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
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
theorem _root_.P2MRelease.sol_GlobalTheory_ZetaHalfPlane_measurable_cutFract : Measurable cutFract := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold cutFract; first | fun_prop | continuity | measurability | simp_all | aesop)
