/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiMainRatioBound`, Prove2Me definition 2e59f728-8f7a-5ba6-b9f5-941de47b2f7d
  https://prove2.me/api/v1/definitions/2e59f728-8f7a-5ba6-b9f5-941de47b2f7d
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

section
open MeasureTheory Set
open scoped Interval
namespace MathlibNt.SieveTheory.LinearSieve
noncomputable def M (z x : ℝ) := Real.log z / Real.log x
noncomputable def dens (z x : ℝ) := Real.log z / (x * (Real.log x)^2)
end MathlibNt.SieveTheory.LinearSieve
end
