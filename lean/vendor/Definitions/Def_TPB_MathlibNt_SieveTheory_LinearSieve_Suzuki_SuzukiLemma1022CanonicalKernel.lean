/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1022CanonicalKernel`, Prove2Me definition 4c2917f1-a882-58df-b715-abdd7fbd4a12
  https://prove2.me/api/v1/definitions/4c2917f1-a882-58df-b715-abdd7fbd4a12
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:37 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1022Down_8571b545bdfb
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1022
set_option autoImplicit false
set_option maxHeartbeats 800000
open Section10CanonicalXi
/-- The conjugated one-step kernel in (10.37). -/
noncomputable def lowerKernel (b E c s : ℝ) : ℝ :=
  b / (s + E) *
    ∫ t in s - 1..s, Real.exp (lowerPhase b c s - lowerPhase b c t)
/-- The canonical analytic input required by the downward-crossing core. -/
def CanonicalKernelGrowth (b E : ℝ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
    0 < s + E ∧ 1 < lowerKernel b E c s
end Section10Lemma1022
end
