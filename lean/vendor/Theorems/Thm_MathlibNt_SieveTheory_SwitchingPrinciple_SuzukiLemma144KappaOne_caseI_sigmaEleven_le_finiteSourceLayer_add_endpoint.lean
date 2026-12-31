/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint`, Prove2Me theorem 63952c98-b322-56f1-a058-d88427a9a52e
  https://prove2.me/theorems/63952c98-b322-56f1-a058-d88427a9a52e
Statement by bm, published 2026-12-23 07:40 UTC.
Proof used: accepted submission 693b4622-6402-468c-a728-721c49d303b9 by bm,
  submitted 2026-12-23 07:40 UTC, accepted 2026-12-23 07:41 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
import Proofs.Sol_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
open MathlibNt
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple

open SuzukiFiniteContinuousLayers
open SuzukiLemma144Equation1410
set_option maxHeartbeats 1200000

theorem MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint
    {S : BoundingSieve} {β s τ σ K : ℝ} {N D z : ℕ}
    (hβ : 1 < β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
    (hD : 1 < (D : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hv2 : 2 ≤ (D : ℝ) ^ (1 / τ))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hwv : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / τ))
    (hvroot : (D : ℝ) ^ (1 / τ) ≤ (D : ℝ) ^ (1 / s))
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ ≤
      suzukiVProduct S z * finiteSourceLayer 1 β N s +
        suzukiVProduct S z *
          ((6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
            Real.log ((D : ℝ) ^ (1 / σ))) * (τ / s)) := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint
