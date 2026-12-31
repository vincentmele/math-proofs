/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Qhat_4fb9759bf888`, Prove2Me definition f36bbfcc-858c-511f-b1cd-87876d1db872
  https://prove2.me/api/v1/definitions/f36bbfcc-858c-511f-b1cd-87876d1db872
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:41 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCanonicalXiConstruction
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEquation1056U_9edddc983837
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1027ExplicitAdjoint
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1028FirstCrossing
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection10Cuto_ca5dedbebfa5
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13PQBridge
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Qhat_3a924eefac98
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

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CutoffCorrectedRatio
open Section10Lemma1028FirstCrossing
open Section10CanonicalXi
open Section10Equation1056UniformStationary
open Section13QhatMajorantClosure

lemma section13Qhat_normalizedMinusBase_continuousOn_compact
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) (S : ℝ) :
    ContinuousOn (normalizedMinusBase (section13Qhat H) xi) (Icc 3 S) := by
  intro s hs
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have hs0 : s ≠ 0 := ne_of_gt hspos
  have hsm0 : 0 < s - 1 := by linarith [hs.1]
  have hQs : 0 < section13Qhat H s :=
    section13Qhat_pos hH.toSection13HatContract hspos
  have hQc : ContinuousAt (section13Qhat H) s :=
    (section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
      (Ioi_mem_nhds hspos)
  have hQmc : ContinuousAt (fun u : ℝ => section13Qhat H (u - 1)) s :=
    ((section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
      (Ioi_mem_nhds hsm0)).comp_of_eq
        (continuousAt_id.sub continuousAt_const) (by simp)
  exact (((hQmc.neg.div (continuousAt_id.mul hQc)
    (mul_ne_zero hs0 (ne_of_gt hQs))).add xi_continuous.continuousAt).sub
      (continuousAt_const.div continuousAt_id hs0)).continuousWithinAt
noncomputable def section13Qhat_minusMajorant_internal
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    QhatMinusMajorant (section13Qhat H) := by
  let h := section13QhatFirstCrossingData hH
  let h27 := section13Qhat_lemma1027AdjointRComparison hH
  exact qhatMinusMajorant_of_uniform_stationary h rfl h27 (by norm_num)
    (section13Qhat_normalizedMinusBase_continuousOn_compact hH (stationaryCutoff h27))
noncomputable def section13Qhat_cutoffMajorant_internal
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    CutoffMajorant (section13Qhat H) := by
  let Q := section13Qhat_minusMajorant_internal hH
  exact
    { xi := xi
      cMinus := Q.cMinus
      cutoff := Q.cutoff
      A := Q.A
      four_le_cutoff := Q.four_le_cutoff
      one_le_A := Q.one_le_A
      majorizes_log := Q.majorizes_log
      envelope_slope_nonpos := Q.envelope_slope_nonpos }
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
