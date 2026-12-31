/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition11_f93f98db51d0`, Prove2Me definition ac3c5fa3-d921-54f7-952e-91d40400bf10
  https://prove2.me/api/v1/definitions/ac3c5fa3-d921-54f7-952e-91d40400bf10
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:25 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLowerSieveFac_21cdcad336ec
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition11_fff407080543
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13PairingComparison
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

section
open scoped Classical BigOperators Interval
open Finset Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
/-- Suzuki (9.5), positive/odd parity source series `T⁺`. -/
noncomputable def suzukiProposition118SourceTPlus (s : ℝ) : ℝ :=
  ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) s
/-- Suzuki (9.5), negative/even parity source series `T⁻`. -/
noncomputable def suzukiProposition118SourceTMinus (s : ℝ) : ℝ :=
  ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1)) s
/-- The genuine source `Q` of Proposition 11.8.  Below `β=2` this is precisely
its source-prescribed initial history, not a Section-13 hat function. -/
noncomputable def suzukiProposition118SourceQ (s : ℝ) : ℝ :=
  if s < 2 then SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude / s
  else suzukiProposition118SourceTPlus s + suzukiProposition118SourceTMinus s
/-- The source Iwaniec pairing `⟨Q,q⟩` from Section 10, with `b=κ=1`. -/
noncomputable def suzukiProposition118SourceQPairing (s : ℝ) : ℝ :=
  section10SignedPairing 1 suzukiProposition118SourceQ
    suzukiProposition118KappaOneSourceAdjoint s
end MathlibNt.SieveTheory
end
