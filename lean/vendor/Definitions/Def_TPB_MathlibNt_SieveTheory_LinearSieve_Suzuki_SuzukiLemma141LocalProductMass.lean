/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma141LocalProductMass`, Prove2Me definition 5d837ae6-a0b1-5f7c-9544-8a8b0b4f5731
  https://prove2.me/api/v1/definitions/5d837ae6-a0b1-5f7c-9544-8a8b0b4f5731
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

section
open scoped Classical BigOperators
open Filter Real Finset
namespace MathlibNt.SieveTheory.SwitchingPrinciple
/-- The finite supported-prime mass below `z`. -/
noncomputable def suzukiPrimeMassBelow (S : BoundingSieve) (z : ℝ) : ℝ :=
  ∑ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), S.nu p
end MathlibNt.SieveTheory.SwitchingPrinciple
end
