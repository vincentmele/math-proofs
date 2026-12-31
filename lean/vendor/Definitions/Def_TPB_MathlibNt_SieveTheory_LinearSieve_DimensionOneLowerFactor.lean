/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_DimensionOneLowerFactor`, Prove2Me definition 01a1df79-f389-59d6-9c75-dba2f9388623
  https://prove2.me/api/v1/definitions/01a1df79-f389-59d6-9c75-dba2f9388623
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:45 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

section
noncomputable section
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open MeasureTheory intervalIntegral
/-- The inner Buchstab integral occurring in both terms of Chen's equations
(26)--(27). -/
noncomputable def jurkatRichertInnerIntegral (u : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..u - 1, Real.log (t - 1) / t
end MathlibNt.SieveTheory.SwitchingPrinciple
end
end
