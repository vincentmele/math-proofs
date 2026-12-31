/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform`, Prove2Me theorem 26250c7e-12a2-5a8b-a119-74d90ede0475
  https://prove2.me/theorems/26250c7e-12a2-5a8b-a119-74d90ede0475
Statement by bm, published 2026-12-23 07:39 UTC.
Proof used: accepted submission 7d77073a-b2ea-4643-a051-e8ed83833083 by bm,
  submitted 2026-12-23 07:40 UTC, accepted 2026-12-23 07:41 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145SourceParameters
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseI_3351379a332a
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
import Proofs.Sol_MathlibNt_SieveTheory_exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology Asymptotics
open MathlibNt
open MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 3600000

theorem MathlibNt.SieveTheory.exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K : ℝ) (N D : ℕ),
        C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
        C1 * K ^ Θ < Real.log (D : ℝ) → Odd N → 3 ≤ N →
        27 * (1 - Δ) / (32 * sourceSigma (D : ℝ) d) ≤
          1 - caseIIConcreteRoundedRelativeBracketSourceLarge
            N (D : ℝ) d Δ (sourceSigma (D : ℝ) d) K := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform
