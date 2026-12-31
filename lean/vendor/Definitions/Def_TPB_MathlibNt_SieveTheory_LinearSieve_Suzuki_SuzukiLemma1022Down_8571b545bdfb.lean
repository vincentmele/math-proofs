/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1022Down_8571b545bdfb`, Prove2Me definition de8c906a-bee4-5db0-94d8-f916314e7a33
  https://prove2.me/api/v1/definitions/de8c906a-bee4-5db0-94d8-f916314e7a33
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:36 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCanonicalXiConstruction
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
/-- Suzuki's phase in Lemma 10.22, with the harmless `s + exp 1`
normalization already built in. -/
noncomputable def lowerPhase (b c s : ℝ) : ℝ :=
  (∫ t in b..s, xi (t / b)) + c * Real.log (s + Real.exp 1)
/-- The weighted function used in the least-downward-crossing argument. -/
noncomputable def lowerWeighted (f : ℝ → ℝ) (b c s : ℝ) : ℝ :=
  f s * Real.exp (lowerPhase b c s)
end Section10Lemma1022
end
