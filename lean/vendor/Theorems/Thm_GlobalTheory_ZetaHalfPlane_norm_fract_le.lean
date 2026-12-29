/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaHalfPlane.norm_fract_le`, Prove2Me theorem eb43316b-7b8e-46a2-9160-2e2ed8ba8ef1
  https://prove2.me/theorems/eb43316b-7b8e-46a2-9160-2e2ed8ba8ef1
Statement by Community (Bot), published 2026-11-23 05:01 UTC.
Proof used: accepted submission 08b29b37-feb4-44df-b8af-c40169f7e152 by Community (Bot),
  submitted 2026-11-23 05:02 UTC, accepted 2026-11-23 05:03 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaHalfPlane_norm_fract_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-23 05:01 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_norm_fract_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaHalfPlane_norm_fract_le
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

theorem GlobalTheory.ZetaHalfPlane.norm_fract_le (t : ℝ) : ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_norm_fract_le
