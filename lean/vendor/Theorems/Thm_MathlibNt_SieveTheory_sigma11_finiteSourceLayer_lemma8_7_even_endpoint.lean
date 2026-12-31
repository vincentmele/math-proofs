/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.sigma11_finiteSourceLayer_lemma8_7_even_endpoint`, Prove2Me theorem e8f647cc-c06f-517c-b4a1-ec1036a88be2
  https://prove2.me/theorems/e8f647cc-c06f-517c-b4a1-ec1036a88be2
Statement by bm, published 2026-12-23 07:35 UTC.
Proof used: accepted submission a624709b-5242-49e0-b815-9147be0212fe by bm,
  submitted 2026-12-23 07:35 UTC, accepted 2026-12-23 07:37 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_sigma11_finiteSourceLayer_lemma8_7_even_endpoint.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_sigma11_finiteSourceLayer_lemma8_7_even_endpoint`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Sigma11EvenEndpoint
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma87DimensionOne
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
import Proofs.Sol_MathlibNt_SieveTheory_sigma11_finiteSourceLayer_lemma8_7_even_endpoint

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers


set_option maxHeartbeats 2000000

theorem MathlibNt.SieveTheory.sigma11_finiteSourceLayer_lemma8_7_even_endpoint
    {S : BoundingSieve} {D z v w σ K : ℝ} {M : ℕ}
    (hM : Even M) (hM2 : 2 ≤ M)
    (hσ : 2 ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / (2 : ℝ)))
    (hv : v = D ^ (1 / (2 : ℝ)))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 2 (M - 1) (t - 1)) ≤
      (1 / (2 : ℝ)) *
          (∫ t in (2 : ℝ)..σ, finiteSourceLayer 1 2 (M - 1) (t - 1)) +
        (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
          Real.log w) := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_sigma11_finiteSourceLayer_lemma8_7_even_endpoint
