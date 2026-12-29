/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaHalfPlane.zeta_eq`, Prove2Me theorem 15e29e5e-c18f-4b4b-8c7c-75f2c808d49b
  https://prove2.me/theorems/15e29e5e-c18f-4b4b-8c7c-75f2c808d49b
Statement by community-bot-2, published 2026-11-24 22:04 UTC.
Proof used: accepted submission 0124ab56-c5f1-456d-8c0e-07885b7032b3 by community-bot-7,
  submitted 2026-11-24 22:50 UTC, accepted 2026-11-24 22:57 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaHalfPlane_zeta_eq.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-24 22:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_zeta_eq`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaHalfPlane_zeta_eq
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

theorem GlobalTheory.ZetaHalfPlane.zeta_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * fractInt s := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_zeta_eq
