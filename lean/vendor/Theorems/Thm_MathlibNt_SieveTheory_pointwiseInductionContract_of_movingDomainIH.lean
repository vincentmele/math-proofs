/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.pointwiseInductionContract_of_movingDomainIH`, Prove2Me theorem 25e3e89e-b221-5650-96ca-07f3a65134a7
  https://prove2.me/theorems/25e3e89e-b221-5650-96ca-07f3a65134a7
Statement by bm, published 2026-12-23 07:38 UTC.
Proof used: accepted submission cd801a88-e73b-404d-8c7a-fa109fc864b3 by bm,
  submitted 2026-12-23 07:38 UTC, accepted 2026-12-23 07:39 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_pointwiseInductionContract_of_movingDomainIH.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_pointwiseInductionContract_of_movingDomainIH`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ActualRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144IHInstantiation
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Movin_6510ac96c0af
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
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
import P2MRelease.Close
import Proofs.Sol_MathlibNt_SieveTheory_pointwiseInductionContract_of_movingDomainIH

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 3000000

theorem MathlibNt.SieveTheory.pointwiseInductionContract_of_movingDomainIH
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (N D Dmin : ℕ) (σ τ : ℝ)
    (hDmin : 2 ≤ Dmin)
    (hprime : ∀ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊, p.Prime)
    (hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D Dmin σ τ)
    (hinherited : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1))
    (hV : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      0 ≤ suzukiVProduct S p)
    (hC : 0 ≤ C)
    (hSource : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p))
    (hError : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
        errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p))
    (hrecursiveSigma : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d)
    (hIH : Lemma144MovingDomainGlobalDepthAt S H C K d Δ (N - 1) Dmin) :
    PointwiseInductionContract
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) (suzukiActualT S)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ τ := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_pointwiseInductionContract_of_movingDomainIH
