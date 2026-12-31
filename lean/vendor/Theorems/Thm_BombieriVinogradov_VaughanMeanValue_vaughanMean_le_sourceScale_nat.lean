/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `BombieriVinogradov.VaughanMeanValue.vaughanMean_le_sourceScale_nat`, Prove2Me theorem 378aada3-f440-5101-9c28-fa780d1cb6ed
  https://prove2.me/theorems/378aada3-f440-5101-9c28-fa780d1cb6ed
Statement by bm, published 2026-12-23 08:34 UTC.
Proof used: accepted submission e16ba46c-55f6-4131-b2ca-9efbc72107a5 by bm,
  submitted 2026-12-23 08:34 UTC, accepted 2026-12-23 08:36 UTC;
  its module is `vendor/Proofs/Sol_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_sourceScale_nat.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 08:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_sourceScale_nat`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_0e80bf1a3059
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_VaughanCutoff_Core
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_VaughanCutoff_Logs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Module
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
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import P2MRelease.Close
import Proofs.Sol_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_sourceScale_nat

set_option autoImplicit false
open BombieriVinogradov
open BombieriVinogradov.VaughanMeanValue

theorem BombieriVinogradov.VaughanMeanValue.vaughanMean_le_sourceScale_nat
    (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q) :
    vaughanMean X Q <=
      200000 * vaughanSourceScale X Q * vaughanLogScale X Q ^ 3 := by p2m_close @P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_sourceScale_nat
