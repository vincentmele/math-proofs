/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIIDyadic`, Prove2Me definition 0ef8d3bb-4bda-5282-8768-ceed6f795f13
  https://prove2.me/api/v1/definitions/0ef8d3bb-4bda-5282-8768-ceed6f795f13
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:19 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIIBlock
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_CharacterSums
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_VaughanIdentity
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_VaughanMeanValue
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
open BombieriVinogradov.VaughanIdentity
def dyadicExponentSet (X : Nat) : Finset Nat :=
  range (Nat.log 2 X + 1)
def typeIIDyadicGlobalBlockSum (u v Y q k : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  restrictedBilinearCharacterSum
    (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
    Y Y Y q chi
def typeIIBlockPairSet (M A B Y : Nat) : Finset (Nat × Nat) :=
  (Icc 1 A ×ˢ Icc 1 B).filter fun pair =>
    M < pair.1 ∧ pair.1 <= 2 * M ∧ pair.1 * pair.2 <= Y
def typeIIBlockPairSum (u v M A B Y q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ pair ∈ typeIIBlockPairSet M A B Y,
    (typeIILeftKernelCoefficient u pair.1 : Complex) * typeIIRightCoefficient v pair.2 *
      chi ((pair.1 * pair.2 : Nat) : ZMod q)
def typeIIDyadicBlockSum (u v X Y q k : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  restrictedBilinearCharacterSum
    (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
    (2 * 2 ^ k) (X / 2 ^ k) Y q chi
def maximalTypeIICharacterNorm (u v X q : Nat)
    (chi : DirichletCharacter Complex q) : Real :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖vaughanS3 u v Y (fun n => chi (n : ZMod q))‖
def typeIIDyadicMean (u v X Q : Nat) : Real :=
  ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
    ∑ chi ∈ primitiveCharacters q, maximalTypeIICharacterNorm u v X q chi
def typeIIBlockMajorant (M N X Q : Nat) : Real :=
  (16 + 4 * Real.log ((X : Real) + 1)) *
    (Real.sqrt (36 * (((2 * M : Nat) : Real) + (Q : Real) ^ 2) *
        (((2 * M : Nat) : Real) * Real.log ((2 * M : Nat) : Real) ^ 2)) *
      Real.sqrt (36 * ((N : Real) + (Q : Real) ^ 2) * (N : Real)))
end BombieriVinogradov.VaughanMeanValue
end
end
