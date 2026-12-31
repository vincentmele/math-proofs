/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.caseI_evenEndpointSigma11Edge`, Prove2Me theorem 2fe9b25e-7397-53fc-8227-639ca8ac56f1
  https://prove2.me/theorems/2fe9b25e-7397-53fc-8227-639ca8ac56f1
Statement by bm, published 2026-12-23 07:37 UTC.
Proof used: accepted submission c8851dc4-6a65-4755-8c5d-a18861999de1 by bm,
  submitted 2026-12-23 07:38 UTC, accepted 2026-12-23 07:39 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_caseI_evenEndpointSigma11Edge.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_caseI_evenEndpointSigma11Edge`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseI_bd7e0f8b859a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Sigma11EvenEndpoint
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
import P2MRelease.Close
import Proofs.Sol_MathlibNt_SieveTheory_caseI_evenEndpointSigma11Edge

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410

set_option maxHeartbeats 2000000

theorem MathlibNt.SieveTheory.caseI_evenEndpointSigma11Edge
    (S : BoundingSieve) {M D : ℕ} {K σ : ℝ}
    (hM : Even M) (hM2 : 2 ≤ M) (hσ : 2 ≤ σ)
    (hD : 1 < (D : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / (2 : ℝ)))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hwroot : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (2 : ℝ)))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    CaseIEvenEndpointSigma11Edge S M D K σ := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_caseI_evenEndpointSigma11Edge
