/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ActualRecurrence`, Prove2Me definition 5a9f4210-1a73-5b94-aa8c-3376870a7107
  https://prove2.me/api/v1/definitions/5a9f4210-1a73-5b94-aa8c-3376870a7107
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:36 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiVnSemanticResolution
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Mathlib.Tactic.Linarith

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
/-- The actual finite parity aggregate: `V_N + V_{N-2} + ...`, stopping at
`V₁` or `V₂`.  In particular depth zero is not inserted into a positive-depth
Suzuki sum. -/
noncomputable def suzukiActualT (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z => suzukiSourceV S 1 D z
  | n + 2, D, z => suzukiSourceV S (n + 2) D z + suzukiActualT S n D z
/-- The literal finite carrier `1 ≤ n ≤ N`, `n ≡ N (mod 2)`. -/
def suzukiActualParityCarrier (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun n => 1 ≤ n ∧ n % 2 = N % 2
/-- The three finite pieces in Suzuki (14.9).  The support already contains
`p < z`; `a` and `b` are respectively `D^(1/σ)` and `D^(1/τ)`. -/
noncomputable def suzukiSigmaZero
    (S : BoundingSieve) (N D z : ℕ) (a : ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p : ℕ => (p : ℝ) < a),
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p
noncomputable def suzukiSigmaOne
    (S : BoundingSieve) (N D z : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter
      (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b),
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p
noncomputable def suzukiSigmaTwo
    (S : BoundingSieve) (N D z : ℕ) (b : ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p : ℕ => b ≤ (p : ℝ)),
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p
end MathlibNt.SieveTheory
end
