/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim146Quantitative`, Prove2Me definition 34aa009f-69ce-5785-a718-a86b0273f6ec
  https://prove2.me/api/v1/definitions/34aa009f-69ce-5785-a718-a86b0273f6ec
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

section
open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def perturbation (D d ε t : ℝ) : ℝ :=
  (1 + (t + ε) ^ d / Real.log D) ^ t
noncomputable def perturbationSlope (D d ε t : ℝ) : ℝ :=
  Real.log (1 + (t + ε) ^ d / Real.log D) +
    t * (d * (t + ε) ^ (d - 1) / Real.log D) /
      (1 + (t + ε) ^ d / Real.log D)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
