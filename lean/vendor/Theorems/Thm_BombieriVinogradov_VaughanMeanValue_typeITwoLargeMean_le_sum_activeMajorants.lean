/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `BombieriVinogradov.VaughanMeanValue.typeITwoLargeMean_le_sum_activeMajorants`, Prove2Me theorem d65b81c2-c8da-570b-a11f-74c3050e2935
  https://prove2.me/theorems/d65b81c2-c8da-570b-a11f-74c3050e2935
Statement by bm, published 2026-12-23 08:25 UTC.
Proof used: accepted submission 29dc52f8-6f28-4be9-b9aa-8c5e80a153b1 by bm,
  submitted 2026-12-23 08:25 UTC, accepted 2026-12-23 08:28 UTC;
  its module is `vendor/Proofs/Sol_BombieriVinogradov_VaughanMeanValue_typeITwoLargeMean_le_sum_activeMajorants.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 08:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_typeITwoLargeMean_le_sum_activeMajorants`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIIDyadic
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwoSum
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
import P2MRelease.Close
import Proofs.Sol_BombieriVinogradov_VaughanMeanValue_typeITwoLargeMean_le_sum_activeMajorants

set_option autoImplicit false
open Complex Finset Real
open scoped BigOperators
open BombieriVinogradov
open BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve

theorem BombieriVinogradov.VaughanMeanValue.typeITwoLargeMean_le_sum_activeMajorants
    (u v X Q : Nat) (hu : 1 <= u) (hX : 2 <= X) (hQ : 1 <= Q) :
    typeITwoLargeMean u v X Q <=
      ∑ k ∈ activeTypeITwoExponentSet u v X,
        typeIIBlockMajorant (2 ^ k) (X / 2 ^ k) X Q := by p2m_close @P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_typeITwoLargeMean_le_sum_activeMajorants
