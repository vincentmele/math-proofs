/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiMovingDerivat_aeacec10e25e`, Prove2Me definition 77c48cab-9525-50f7-98b1-b72bff250e26
  https://prove2.me/api/v1/definitions/77c48cab-9525-50f7-98b1-b72bff250e26
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:36 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

section
open Set Filter Topology
open scoped Classical
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- The pointwise DDE allowance divided by the positive weighted hat layer. -/
noncomputable def compactDerivativeRatio
    (H : Section13HatLayers) (sign : ErrorSign) (t : ℝ) : ℝ :=
  (t * H.T sign.opposite (t - 1)) / weightedHat H sign t
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
