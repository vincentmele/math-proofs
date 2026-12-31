/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne`, Prove2Me definition 6856adb1-831c-56e4-8910-beaaa400f7c0
  https://prove2.me/api/v1/definitions/6856adb1-831c-56e4-8910-beaaa400f7c0
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
namespace SwitchingPrinciple

/-- Suzuki's `y₁ = D^(1/(β+1))`. -/
noncomputable def suzukiYOne (D β : ℝ) : ℝ := D ^ (1 / (β + 1))
/-- The exact finite normalized base object `V₁(D,z)/V(z)` from Lemma 7.1:

`∑_{y₁ ≤ p < z} ν(p) V(p)/V(z)`.

Only supported primes occur, as required by the finite `BoundingSieve` model.
The `D` argument in the production prime-sum is the power-coordinate parameter;
for the constant test function used here it does not affect the value. -/
noncomputable def suzukiVOneNormalized
    (S : BoundingSieve) (D β z : ℝ) : ℝ :=
  suzukiLemmaEightSixPrimeSum S D (suzukiYOne D β) z (fun _ => 1)
/-- The finite Euler product `V(z)` on the production support. -/
noncomputable def suzukiVProduct (S : BoundingSieve) (z : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
    (1 - S.nu p)
/-- The unnormalized finite base object `V₁(D,z)`.  Expanding the normalized
prime sum gives exactly `∑_{y₁≤p<z} ν(p)V(p)`. -/
noncomputable def suzukiVOne
    (S : BoundingSieve) (D β z : ℝ) : ℝ :=
  suzukiVProduct S z * suzukiVOneNormalized S D β z
end SwitchingPrinciple
end MathlibNt.SieveTheory
end
