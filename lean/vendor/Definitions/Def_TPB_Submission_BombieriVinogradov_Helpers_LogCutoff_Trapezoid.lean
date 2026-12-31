/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Helpers_LogCutoff_Trapezoid`, Prove2Me definition d23f2f7d-046d-5843-a803-1f7f192cf92f
  https://prove2.me/api/v1/definitions/d23f2f7d-046d-5843-a803-1f7f192cf92f
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:18 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Helpers_LogCutoff_IntervalBox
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
open scoped Convolution FourierTransform Interval
namespace BombieriVinogradov.LogCutoff
/-- A normalized convolution of two interval boxes. Its plateau is wider
than the integer-log range on both sides, so all relevant samples are strict
continuity points. -/
def logTrapezoid (eps L : Real) : Real -> Complex :=
  (eps : Complex)⁻¹ •
    (intervalBox 0 eps ⋆[ContinuousLinearMap.mul Complex Complex]
      intervalBox (-2 * eps) (L + eps))
def centerMajorant (A : Real) : Real -> Real :=
  (Icc 0 A⁻¹).indicator fun _ => A
def middleMajorant (A eps : Real) : Real -> Real :=
  (Ioc A⁻¹ eps⁻¹).indicator fun x => x⁻¹
def tailMajorant (eps : Real) : Real -> Real :=
  (Ioi eps⁻¹).indicator fun x => eps⁻¹ * x ^ (-2 : Real)
def positiveSpectralMajorant (A eps : Real) : Real -> Real :=
  centerMajorant A + middleMajorant A eps + tailMajorant eps
def spectralMajorant (A eps : Real) (x : Real) : Real :=
  positiveSpectralMajorant A eps |x|
end BombieriVinogradov.LogCutoff
end
end
