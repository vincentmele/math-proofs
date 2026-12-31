/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.claim145_caseA_lowS_actual_uniform_in_S`, Prove2Me theorem 4985d0ec-887b-5d13-9de3-81e403d34204
  https://prove2.me/theorems/4985d0ec-887b-5d13-9de3-81e403d34204
Statement by bm, published 2026-12-23 07:40 UTC.
Proof used: accepted submission c242e1a7-06e5-4717-9b4c-c7bd21ca2999 by bm,
  submitted 2026-12-23 07:40 UTC, accepted 2026-12-23 07:44 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_claim145_caseA_lowS_actual_uniform_in_S.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_claim145_caseA_lowS_actual_uniform_in_S`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseALowSFinal
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145Sourc_53c6a420d106
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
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
import Proofs.Sol_MathlibNt_SieveTheory_claim145_caseA_lowS_actual_uniform_in_S

open scoped Classical BigOperators
open Filter Topology Asymptotics Set
open MathlibNt
open MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1600000

theorem MathlibNt.SieveTheory.claim145_caseA_lowS_actual_uniform_in_S
    (H : Section13HatLayers) {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧ ∀ S : BoundingSieve,
      Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 1 := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_claim145_caseA_lowS_actual_uniform_in_S
