/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Fejer`, Prove2Me definition 7e2226d1-a7b3-5c3d-b91c-870684e42ef2
  https://prove2.me/api/v1/definitions/7e2226d1-a7b3-5c3d-b91c-870684e42ef2
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:17 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
/-- The standard additive phase `exp(2 * pi * i * x)`. -/
def additivePhase (x : Real) : Complex :=
  circleMap 0 1 (2 * Real.pi * x)
/-- The finite geometric sum whose squared norm is the Fejer kernel. -/
def phaseSum (N : Nat) (x : Real) : Complex :=
  ∑ j ∈ range N, additivePhase ((j : Real) * x)
/-- Distance from a representative in `(-1, 1)` to the nearest integer. -/
def phaseDistance (x : Real) : Real := min |x| (1 - |x|)
/-- Vaughan's normalized Fejer kernel, with the harmless value zero at `N = 0`. -/
def fejerKernel (N : Nat) (x : Real) : Real :=
  (2 / (N : Real)) * ‖phaseSum N x‖ ^ 2
end BombieriVinogradov.LargeSieve
end
end
