/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIIExactRa_b834580875d2`, Prove2Me definition 68b68906-30f2-5a10-9b1d-8db4dd78c08c
  https://prove2.me/api/v1/definitions/68b68906-30f2-5a10-9b1d-8db4dd78c08c
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers

/-- The algebraic endpoint coefficient with the exact cubic product ratio
retained.  This scale-free definition lives upstream of both the rounded
transport bridge and the source-large uniform cutoff. -/
noncomputable def caseIIAlgebraicEndpointCoeffSourceLarge
    (N : ℕ) (D σ K : ℝ) : ℝ :=
  9 * K * finiteSourceLayer 1 2 N 3 +
    18 * K ^ 2 * σ * (1 + 3 * K / Real.log D) *
      finiteSourceLayer 1 2 (N - 1) 2
/-- The `C`-independent cubic `q_D(3)` relative coefficient, retaining the
exact source factor `1 + 3K/log D`. -/
noncomputable def caseIIQDRelativeEndpointCoeffSourceLarge
    (D Δ K : ℝ) : ℝ :=
  216 * K ^ 2 * (1 + 3 * K / Real.log D) * ((3 : ℝ) / 2) ^ Δ
/-- Positive finite endpoint terms used by the source-large-log Case-II
producer. -/
noncomputable def caseIIEndpointRelativeCoeffSourceLarge
    (N : ℕ) (D Δ σ K : ℝ) : ℝ :=
  caseIIAlgebraicEndpointCoeffSourceLarge N D σ K * (Real.log D) ^ (Δ - 1) +
    σ * caseIIQDRelativeEndpointCoeffSourceLarge D Δ K / Real.log D +
    27 * K * (Real.log D) ^ (Δ - 1)
end MathlibNt.SieveTheory
end
