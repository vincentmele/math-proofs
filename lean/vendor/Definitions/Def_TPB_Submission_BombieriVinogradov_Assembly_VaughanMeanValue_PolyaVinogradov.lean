/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_PolyaVinogradov`, Prove2Me definition 798255c0-6391-578c-8d5f-120c78a791fc
  https://prove2.me/api/v1/definitions/798255c0-6391-578c-8d5f-120c78a791fc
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
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.VaughanMeanValue

noncomputable local instance polyaVinogradovUnitFintype
    (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
def oneIntegerCoefficient (_ : Int) : Complex := 1
def phaseReciprocalWeight (q a : Nat) : Real :=
  ((q : Real) / 2) * (((a : Real))⁻¹ + ((q - a : Nat) : Real)⁻¹)
def unitValues (q : Nat) : Finset Nat :=
  Finset.univ.image fun u : (ZMod q)ˣ => u.val.val
end BombieriVinogradov.VaughanMeanValue
end
end
