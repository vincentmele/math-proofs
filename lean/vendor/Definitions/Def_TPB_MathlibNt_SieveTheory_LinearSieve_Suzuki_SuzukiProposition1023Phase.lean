/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition1023Phase`, Prove2Me definition 6113a0c1-d575-5ae0-bb25-d2aaec2869a3
  https://prove2.me/api/v1/definitions/6113a0c1-d575-5ae0-bb25-d2aaec2869a3
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCanonicalXiConstruction
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10CanonicalXi
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable def phaseThreshold : ℝ := Real.exp 2
noncomputable def phaseLogConstant : ℝ := xi phaseThreshold + 3
noncomputable def phaseConstant : ℝ :=
  xi phaseThreshold + Real.log phaseLogConstant
end Section10CanonicalXi
end
