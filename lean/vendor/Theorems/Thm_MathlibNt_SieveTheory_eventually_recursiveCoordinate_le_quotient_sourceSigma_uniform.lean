/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform`, Prove2Me theorem dfe1e182-a30b-50f2-8737-94899d8d5c11
  https://prove2.me/theorems/dfe1e182-a30b-50f2-8737-94899d8d5c11
Statement by bm, published 2026-12-23 07:35 UTC.
Proof used: accepted submission 80189090-67a5-49ad-a60d-3997c9955af4 by bm,
  submitted 2026-12-23 07:35 UTC, accepted 2026-12-23 07:37 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Recur_a4e832d468f0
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
import Proofs.Sol_MathlibNt_SieveTheory_eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform

open scoped Classical BigOperators Interval
open Filter Finset Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000

theorem MathlibNt.SieveTheory.eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform
    {d : ℝ} (hd : 1 < d) :
    ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (s : ℝ), 2 ≤ s →
      ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
          (sourceSigma (D : ℝ) d) s,
        recursiveCoordinate D p ≤
          sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform
