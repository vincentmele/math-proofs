/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Helpers_LogCutoff_IntervalBox`, Prove2Me definition 2e80513f-742e-5d23-aaef-64a3c64d8a36
  https://prove2.me/api/v1/definitions/2e80513f-742e-5d23-aaef-64a3c64d8a36
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:17 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
set_option autoImplicit false
noncomputable section
open Complex MeasureTheory Real Set
open scoped FourierTransform Interval
namespace BombieriVinogradov.LogCutoff
/-- The complex indicator of a closed real interval. -/
def intervalBox (a b : Real) : Real -> Complex :=
  (Icc a b).indicator fun _ => 1
end BombieriVinogradov.LogCutoff
end
end
