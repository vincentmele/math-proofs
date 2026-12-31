/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_5aa6d262269e`, Prove2Me definition 666644f1-0df4-588a-81dd-dc881294554d
  https://prove2.me/api/v1/definitions/666644f1-0df4-588a-81dd-dc881294554d
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:21 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.Compact

section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
/-- The weighted upper-minus-lower difference of the actual finite-step solution. -/
def delayDifference (A : ℝ) (u : ℝ) : ℝ :=
  delayWeight A false u - delayWeight A true u
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
