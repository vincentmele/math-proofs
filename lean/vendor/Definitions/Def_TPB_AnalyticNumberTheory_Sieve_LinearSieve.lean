/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_AnalyticNumberTheory_Sieve_LinearSieve`, Prove2Me definition d2311bd5-7bcc-55e8-8177-ec8298580468
  https://prove2.me/api/v1/definitions/d2311bd5-7bcc-55e8-8177-ec8298580468
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:33 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.Linarith

section
namespace AnalyticNumberTheory.Sieve
open Real BoundingSieve
open scoped Classical
/-- Standard sieve product over the prime factors of `prodPrimes`:
`V_S = ∏_{p | prodPrimes} (1 - ν(p))`.
For a classical `SieveProblem`, where `prodPrimes` is the product of
primes below `z`, this equals `sieveProduct`
(`sieveProduct_eq_sieveProductPrimeFactors`).
For the modified Chen sieve, `prodPrimes` already excludes 2 and the
prime divisors of `N`, so this definition applies directly without
requiring the representation through `SieveProblem.z`. -/
noncomputable def sieveProductPrimeFactors (S : BoundingSieve) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)
end AnalyticNumberTheory.Sieve
end
