/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEquation1053KernelExpansion`, Prove2Me definition ce231c99-11d3-5c2f-9061-2e4596743ae4
  https://prove2.me/api/v1/definitions/ce231c99-11d3-5c2f-9061-2e4596743ae4
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:37 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEquation1053MinusExclusion
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEquation1053NonCircular
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Equation1053KernelExpansion
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
open Section10Equation1053NonCircular
/-- The exact scalar ratio occurring after the source-correct pairing step.
At stationarity its prefactor is the `(10.45)` quantity
`A = ξ(s)-c-2/s`; proving this ratio `< 1` is precisely the first unresolved
scalar inequality.  It is declared as an object, not assumed by any record. -/
noncomputable def equation1056ScalarRatio
    (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  (ξ s - c - 2 / s) *
    (∫ t in s - 1..s,
      Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) /
    Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c (s - 1))
/-- Unique earliest scalar frontier left by the source audit.  A complete
internalization of (10.47)--(10.53) must prove this at a sufficiently large
explicit `c` and cutoff, from canonical ξ bounds and the explicit rational
adjoint estimates. -/
def Equation1053EarliestScalarInequality (ξ : ℝ → ℝ) (c s : ℝ) : Prop :=
  equation1056ScalarRatio ξ c s < 1
end Section10Equation1053KernelExpansion
end
