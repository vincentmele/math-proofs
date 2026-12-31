/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwoSum`, Prove2Me definition 0bb209c1-60a3-58fd-8eb3-514020b4dda5
  https://prove2.me/api/v1/definitions/0bb209c1-60a3-58fd-8eb3-514020b4dda5
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:22 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIIDyadic
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwoDyadic
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_CharacterSums
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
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
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def typeITwoLargeMean (u v X Q : Nat) : Real :=
  ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
    ∑ chi ∈ primitiveCharacters q, maximalTypeITwoLargeCharacterNorm u v X q chi
def activeTypeITwoExponentSet (u v X : Nat) : Finset Nat :=
  (dyadicExponentSet X).filter fun k => u < 2 * 2 ^ k ∧ 2 ^ k < u * v
def typeITwoSourceCore (X u Q : Nat) : Real :=
  2 * (X : Real) + 2 * ((X : Real) * (Q : Real) / Real.sqrt (u : Real)) +
    2 * ((u : Real) * Real.sqrt (X : Real) * (Q : Real)) +
      2 * (Real.sqrt (X : Real) * (Q : Real) ^ 2)
end BombieriVinogradov.VaughanMeanValue
end
end
