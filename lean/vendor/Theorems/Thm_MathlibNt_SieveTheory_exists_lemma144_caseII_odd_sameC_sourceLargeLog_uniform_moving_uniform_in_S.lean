/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S`, Prove2Me theorem de49d131-e9f1-5cbc-a6ab-22b5620a9d6f
  https://prove2.me/theorems/de49d131-e9f1-5cbc-a6ab-22b5620a9d6f
Statement by bm, published 2026-12-23 07:51 UTC.
Proof used: accepted submission 53860e20-d96f-4dd6-9f4d-357887a945be by bm,
  submitted 2026-12-23 07:51 UTC, accepted 2026-12-23 07:53 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:51 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145SourceParameters
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseIIFinalBoundary
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Movin_6510ac96c0af
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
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
import P2MRelease.Close
import Proofs.Sol_MathlibNt_SieveTheory_exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 5000000

theorem MathlibNt.SieveTheory.exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
    (H : Section13HatLayers)
    {Dmin : ℕ} {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (hDmin : 2 ≤ Dmin) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (S : BoundingSieve) (C1 C K : ℝ) (N D : ℕ) (s : ℝ),
        C1min ≤ C1 → 3 ≤ C → 2 ≤ K → 2 ≤ D →
        HasDimensionOneLocalProductBound S K →
        C1 * K ^ Θ < Real.log (D : ℝ) →
        Odd N → 3 ≤ N → 1 < s → s ≤ 3 →
        Lemma144MovingDomainGlobalDepthAt S H C K d Δ (N - 1) Dmin →
        Lemma144CaseIISameCAt S H N D d Δ C K s := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
