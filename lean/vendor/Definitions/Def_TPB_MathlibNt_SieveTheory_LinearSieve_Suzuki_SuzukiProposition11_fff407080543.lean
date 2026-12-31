/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition11_fff407080543`, Prove2Me definition 7661c386-5e24-53aa-aaa0-ce932301727a
  https://prove2.me/api/v1/definitions/7661c386-5e24-53aa-aaa0-ce932301727a
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:24 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteLowerBoundaryLimit
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.ProjIcc

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers


set_option autoImplicit false
/-- Proposition 10.8(ii), specialized source adjoint
`q=q₁=r_{1,+1}`. -/
def suzukiProposition118KappaOneSourceAdjoint (s : ℝ) : ℝ := s - 1
/-- The §15.2 values `ρ=1` and `β=ρ+1=2`. -/
def suzukiProposition118KappaOneRho : ℝ := 1
def suzukiProposition118KappaOneBeta : ℝ :=
  suzukiProposition118KappaOneRho + 1
/-- Proposition 11.8(iii)'s boundary evaluation of `⟨Q,q⟩`, specialized to
`κ=1, β=2`, but with the genuine production boundary constant inserted.
The source formula is
`-q(β) B + A q(β-1)` after the zero exponents are removed. -/
noncomputable def suzukiProposition118LowerBoundaryPairingScalar (A : ℝ) : ℝ :=
  -suzukiProposition118KappaOneSourceAdjoint
      suzukiProposition118KappaOneBeta * suzukiLowerBoundaryLimit +
    A * suzukiProposition118KappaOneSourceAdjoint
      (suzukiProposition118KappaOneBeta - 1)
end MathlibNt.SieveTheory
end
