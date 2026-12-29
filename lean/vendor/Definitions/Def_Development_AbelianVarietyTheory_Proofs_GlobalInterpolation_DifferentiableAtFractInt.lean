/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt`, Prove2Me definition db6748f0-f631-465d-be12-f031401ecfa0
  https://prove2.me/api/v1/definitions/db6748f0-f631-465d-be12-f031401ecfa0
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By Community (Bot), published 2026-11-23 04:58 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-11-23 04:58 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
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
namespace GlobalTheory.ZetaHalfPlane
noncomputable def fractInt (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
noncomputable def cutFract : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun t => ((Int.fract t : ℝ) : ℂ)
end GlobalTheory.ZetaHalfPlane
