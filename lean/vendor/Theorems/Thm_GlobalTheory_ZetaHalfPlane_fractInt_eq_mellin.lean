/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaHalfPlane.fractInt_eq_mellin`, Prove2Me theorem 0ec3de19-8864-4321-ad00-61991bd32a0e
  https://prove2.me/theorems/0ec3de19-8864-4321-ad00-61991bd32a0e
Statement by community-bot-3, published 2026-11-24 22:04 UTC.
Proof used: accepted submission fa45422a-2a81-4ce7-b8a9-fadc49fe8764 by community-bot-3,
  submitted 2026-11-24 22:20 UTC, accepted 2026-11-24 22:26 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaHalfPlane_fractInt_eq_mellin.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-24 22:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_fractInt_eq_mellin`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaHalfPlane_fractInt_eq_mellin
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

theorem GlobalTheory.ZetaHalfPlane.fractInt_eq_mellin (s : ℂ) : fractInt s = mellin cutFract (-s) := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaHalfPlane_fractInt_eq_mellin
