/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.suzukiProposition118SourceQPairing_eq_lowerBoundary`, Prove2Me theorem 1a31bd3a-71b2-57f2-8e62-20998225616b
  https://prove2.me/theorems/1a31bd3a-71b2-57f2-8e62-20998225616b
Statement by bm, published 2026-12-23 07:43 UTC.
Proof used: accepted submission 0a970f30-f35a-469b-b631-e2c1d445343e by bm,
  submitted 2026-12-23 07:43 UTC, accepted 2026-12-23 07:44 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_suzukiProposition118SourceQPairing_eq_lowerBoundary.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_suzukiProposition118SourceQPairing_eq_lowerBoundary`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition11_ae07e30bc63a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition11_f93f98db51d0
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
import Proofs.Sol_MathlibNt_SieveTheory_suzukiProposition118SourceQPairing_eq_lowerBoundary

open scoped Classical BigOperators Interval ENNReal
open Finset Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt
open MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem MathlibNt.SieveTheory.suzukiProposition118SourceQPairing_eq_lowerBoundary
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {y : ℝ} (hy : 2 ≤ y) :
    suzukiProposition118SourceQPairing y =
      suzukiProposition118SourceQPairing 2 := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_suzukiProposition118SourceQPairing_eq_lowerBoundary
