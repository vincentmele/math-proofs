/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_AnalyticNumberTheory_Sieve_GoldbachDensity`, Prove2Me definition 134ecbfb-cc4b-5d02-a5f4-3f94eb108612
  https://prove2.me/api/v1/definitions/134ecbfb-cc4b-5d02-a5f4-3f94eb108612
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:55 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:55 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

section
namespace AnalyticNumberTheory.Sieve
open Finset Real
/-- Goldbach local density: `ν(d) = ∏_{p | d} 1/(p-1)`. -/
noncomputable def goldbachNu : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun r => 1 / ((r : ℝ) - 1))
/-- The Goldbach density has the expected value on a prime. -/
theorem goldbachNu_apply_prime {p : ℕ} (hp : p.Prime) :
    goldbachNu p = 1 / ((p : ℝ) - 1) := by
  simp [goldbachNu, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
    Nat.Prime.primeFactors hp]
/-- The Goldbach density is multiplicative. -/
theorem goldbachNu_isMultiplicative : goldbachNu.IsMultiplicative := by
  exact ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
/-- The Goldbach density is positive at every prime. -/
theorem goldbachNu_pos_of_prime {p : ℕ} (hp : p.Prime) : 0 < goldbachNu p := by
  rw [goldbachNu_apply_prime hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : 0 < (p : ℝ) - 1 := by linarith
  exact one_div_pos.mpr hden
/-- The Goldbach density is bounded by one at every prime larger than two. -/
theorem goldbachNu_lt_one_of_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    goldbachNu p < 1 := by
  rw [goldbachNu_apply_prime hp]
  have hp2r : (2 : ℝ) < p := by exact_mod_cast hp2
  have hden_pos : 0 < (p : ℝ) - 1 := by linarith
  rw [div_lt_iff₀ hden_pos, one_mul]
  linarith
end AnalyticNumberTheory.Sieve
end
