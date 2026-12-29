/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaHalfPlane.measurable_fract_ofReal`, Prove2Me theorem c6a44f46-0ea2-450e-a7ff-2ee3b7a4cab2
  https://prove2.me/theorems/c6a44f46-0ea2-450e-a7ff-2ee3b7a4cab2
Statement by Community (Bot), published 2026-11-23 07:50 UTC.
Proof used: accepted submission b7076995-5d89-44c0-84c5-14aa6fad871d by もち,
  submitted 2026-12-08 11:21 UTC, accepted 2026-12-08 11:25 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaHalfPlane_measurable_fract_ofReal.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-23 07:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_measurable_fract_ofReal`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaHalfPlane_measurable_fract_ofReal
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

theorem GlobalTheory.ZetaHalfPlane.measurable_fract_ofReal : Measurable fun t : ℝ => ((Int.fract t : ℝ) : ℂ) := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_measurable_fract_ofReal
