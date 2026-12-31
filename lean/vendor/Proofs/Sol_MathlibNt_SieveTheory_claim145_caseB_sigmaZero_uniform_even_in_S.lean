/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.claim145_caseB_sigmaZero_uniform_even_in_S`, Prove2Me theorem 7fc22c08-65b5-53bc-b56f-57b110037962
  https://prove2.me/theorems/7fc22c08-65b5-53bc-b56f-57b110037962
Submission 526d33d1-f9d4-462a-9ebd-3e21c9cc03ea by bm,
  submitted 2026-12-23 07:43 UTC, accepted 2026-12-23 07:43 UTC.
Statement by bm, published 2026-12-23 07:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:43 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_claim145_caseB_sigmaZero_uniform_even_in_S`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ActualRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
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
import Theorems.Thm_MathlibNt_SieveTheory_claim145_caseB_sigmaZero_uniform_strict_in_S

open scoped Classical BigOperators
open Finset
open MathlibNt
open MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1600000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_claim145_caseB_sigmaZero_uniform_even_in_S
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ S : BoundingSieve, ∀ (C1 C K : ℝ) (N D z : ℕ),
        C1min ≤ C1 → CB ≤ C → 2 ≤ K →
        HasDimensionOneLocalProductBound S K → 2 ≤ D →
        C1 * K ^ Θ < Real.log (D : ℝ) → Even N → 2 ≤ N →
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) →
        suzukiSigmaZero S N D z
            ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) ≤
          (CB / C) * (C * claim14_5Scale S H N (D : ℝ) d Δ
            (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) := by
  obtain ⟨C1min, CB, hC1min, hCB, hstrict⟩ :=
    claim145_caseB_sigmaZero_uniform_strict_in_S H hΔ0 hΔ1 hd hTheta hH
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro S C1 C K N D z hC1 hCBC hK hlocal hD hlarge _hEven hN hz
  exact hstrict S C1 C K N D z hC1 hCBC hK hlocal hD hlarge hN hz
