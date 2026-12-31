/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_FourierBridge`, Prove2Me definition 2e03d708-94b6-5f53-a50a-bc4c06d01a53
  https://prove2.me/api/v1/definitions/2e03d708-94b6-5f53-a50a-bc4c06d01a53
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:17 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
set_option autoImplicit false
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue


def fourierTwist (xi : Real) (a : Nat -> Complex) (m : Nat) : Complex :=
  Real.fourierChar (xi * Real.log (m : Real)) • a m
end BombieriVinogradov.VaughanMeanValue
end
end
