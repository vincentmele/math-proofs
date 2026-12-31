/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwoDyadic`, Prove2Me definition 3f385a7e-5554-55ee-a226-d9d09ad31321
  https://prove2.me/api/v1/definitions/3f385a7e-5554-55ee-a226-d9d09ad31321
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:20 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIIDyadic
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwo
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwoBlock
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
def typeITwoLargeCoefficient (u v m : Nat) : Complex :=
  if u < m then (typeITwoKernelCoefficient u v m : Complex) else 0
def typeITwoDyadicGlobalBlockSum (u v Y q k : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  restrictedBilinearCharacterSum
    (typeITwoBlockLeftCoefficient u v (2 ^ k)) typeITwoRightCoefficient
    Y Y Y q chi
def typeITwoBlockPairSum (u v M A B Y q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ pair ∈ typeIIBlockPairSet M A B Y,
    typeITwoLargeCoefficient u v pair.1 *
      chi ((pair.1 * pair.2 : Nat) : ZMod q)
def typeITwoDyadicBlockSum (u v X Y q k : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  restrictedBilinearCharacterSum
    (typeITwoBlockLeftCoefficient u v (2 ^ k)) typeITwoRightCoefficient
    (2 * 2 ^ k) (X / 2 ^ k) Y q chi
def maximalTypeITwoLargeCharacterNorm (u v X q : Nat)
    (chi : DirichletCharacter Complex q) : Real :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖typeITwoLargeCharacterSum u v Y q chi‖
end BombieriVinogradov.VaughanMeanValue
end
end
