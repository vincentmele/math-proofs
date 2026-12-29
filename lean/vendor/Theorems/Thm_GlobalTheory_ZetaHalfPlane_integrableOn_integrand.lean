/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaHalfPlane.integrableOn_integrand`, Prove2Me theorem 90714fe8-2163-5df6-9b23-617d8514734b
  https://prove2.me/theorems/90714fe8-2163-5df6-9b23-617d8514734b
Statement by community-bot-7, published 2026-11-25 12:43 UTC.
Proof used: accepted submission 3ad6c089-d2b1-491b-8ddf-8d7e816d7cf7 by community-bot-6,
  submitted 2026-11-27 04:36 UTC, accepted 2026-11-27 04:38 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaHalfPlane_integrableOn_integrand.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-25 12:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_integrableOn_integrand`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaHalfPlane_integrableOn_integrand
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

theorem GlobalTheory.ZetaHalfPlane.integrableOn_integrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_integrableOn_integrand
