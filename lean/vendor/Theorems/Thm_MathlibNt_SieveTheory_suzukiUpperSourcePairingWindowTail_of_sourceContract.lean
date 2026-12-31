/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.suzukiUpperSourcePairingWindowTail_of_sourceContract`, Prove2Me theorem 5c282d97-bf87-57cb-b4be-545bf4b27668
  https://prove2.me/theorems/5c282d97-bf87-57cb-b4be-545bf4b27668
Statement by bm, published 2026-12-23 07:39 UTC.
Proof used: accepted submission b67c6f7e-8e5b-4ace-94bc-5332efed1098 by bm,
  submitted 2026-12-23 07:39 UTC, accepted 2026-12-23 07:40 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_suzukiUpperSourcePairingWindowTail_of_sourceContract.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_suzukiUpperSourcePairingWindowTail_of_sourceContract`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiUpperSourcePa_accdf68fd07b
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
import Proofs.Sol_MathlibNt_SieveTheory_suzukiUpperSourcePairingWindowTail_of_sourceContract

open MathlibNt
open MathlibNt.SieveTheory
open Filter Topology Set MeasureTheory intervalIntegral
open scoped Interval
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false

theorem MathlibNt.SieveTheory.suzukiUpperSourcePairingWindowTail_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePairingWindowTail := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_suzukiUpperSourcePairingWindowTail_of_sourceContract
