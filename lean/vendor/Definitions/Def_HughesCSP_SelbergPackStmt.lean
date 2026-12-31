/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_SelbergPackStmt`, Prove2Me definition e08a9f72-8be8-5166-bff9-3ed43eb28471
  https://prove2.me/api/v1/definitions/e08a9f72-8be8-5166-bff9-3ed43eb28471
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:40 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors

set_option maxSynthPendingDepth 3

namespace HughesCSP

open scoped BigOperators ArithmeticFunction.omega

noncomputable section

namespace SelbergPack

/-- Data for a finite weighted sieve problem (SS4SieveLemmas.lean, `Sieve`). -/
structure Sieve where mk ::
  /-- Finite support of integers being sifted. -/
  support : Finset ℕ
  /-- Product of the primes used by the sieve. -/
  prodPrimes : ℕ
  prodPrimes_squarefree : Squarefree prodPrimes
  /-- Nonnegative weights on the support. -/
  weights : ℕ → ℝ
  weights_nonneg : ∀ n : ℕ, 0 ≤ weights n
  /-- Main term for the weighted support. -/
  totalMass : ℝ
  /-- Local density arithmetic function. -/
  nu : ArithmeticFunction ℝ
  nu_mult : nu.IsMultiplicative
  nu_pos_of_prime : ∀ p : ℕ, p.Prime → p ∣ prodPrimes → 0 < nu p
  nu_lt_one_of_prime : ∀ p : ℕ, p.Prime → p ∣ prodPrimes → nu p < 1

namespace Sieve

/-- SS4SieveLemmas.lean `multSum`: the weighted count of support elements divisible by `d`. -/
def multSum (s : Sieve) (d : ℕ) : ℝ :=
  ∑ n ∈ s.support, if d ∣ n then s.weights n else 0

/-- SS4SieveLemmas.lean `rem`: the remainder `multSum d - nu d * totalMass`. -/
def rem (s : Sieve) (d : ℕ) : ℝ :=
  s.multSum d - s.nu d * s.totalMass

/-- SS4SieveLemmas.lean `siftedSum`: the weighted count of support elements coprime to `prodPrimes`. -/
def siftedSum (s : Sieve) : ℝ :=
  ∑ d ∈ s.support, if Nat.Coprime s.prodPrimes d then s.weights d else 0

/-- SS4SieveLemmas.lean `selbergTerms`: `g = nu · ∏_{p | ·} 1/(1 - nu p)`. -/
def selbergTerms (s : Sieve) : ArithmeticFunction ℝ :=
  s.nu.pmul (ArithmeticFunction.prodPrimeFactors fun p => 1 / (1 - s.nu p))

end Sieve

/-- SS4Selberg.lean `SelbergSieve`: a sieve with a level `1 ≤ level`. -/
structure SelbergSieve extends Sieve where mk ::
  level : ℝ
  one_le_level : 1 ≤ level

namespace SelbergSieve

/-- SS4Selberg.lean `selbergBoundingSum`: the sum of `selbergTerms l` over `l ∣ prodPrimes`
with `l ^ 2 ≤ level` (the square taken in ℕ, then cast to ℝ, as in the pack). -/
def selbergBoundingSum (s : SelbergSieve) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors, if ((l ^ 2 : ℕ) : ℝ) ≤ s.level then s.selbergTerms l else 0

end SelbergSieve

/-- SS4MainResults.lean `fundamental_theorem_simple`. -/
def FundamentalTheoremSimple : Prop :=
  ∀ s : SelbergSieve,
    s.siftedSum ≤
      s.totalMass / s.selbergBoundingSum +
        ∑ d ∈ s.prodPrimes.divisors, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0

end SelbergPack

end

end HughesCSP
