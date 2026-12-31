/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Helpers_LogCutoff_Integer`, Prove2Me definition 3d263e2b-6a71-5a6b-9c20-22ae173fca20
  https://prove2.me/api/v1/definitions/3d263e2b-6a71-5a6b-9c20-22ae173fca20
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:19 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Helpers_LogCutoff_Trapezoid
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
set_option autoImplicit false
noncomputable section
open Complex MeasureTheory Real Set
open scoped FourierTransform
namespace BombieriVinogradov.LogCutoff
/-- The logarithmic gap between consecutive positive integers. -/
def integerLogGap (Y : Nat) : Real :=
  Real.log ((Y + 1 : Nat) : Real) - Real.log (Y : Real)
/-- One quarter of the consecutive-integer logarithmic gap. -/
def integerLogEpsilon (Y : Nat) : Real :=
  integerLogGap Y / 4
/-- The trapezoidal log-space cutoff adapted to the integer endpoint `Y`. -/
def integerLogCutoff (Y : Nat) : Real -> Complex :=
  logTrapezoid (integerLogEpsilon Y) (Real.log (Y : Real))
end BombieriVinogradov.LogCutoff
end
end
