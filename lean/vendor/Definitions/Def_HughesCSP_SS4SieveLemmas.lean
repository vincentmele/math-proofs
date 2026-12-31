/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_SS4SieveLemmas`, Prove2Me definition 6445b1f3-9526-5dba-854e-61dca6489485
  https://prove2.me/api/v1/definitions/6445b1f3-9526-5dba-854e-61dca6489485
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:43 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4AuxResults
import Definitions.Def_HughesCSP_SS4ForMathlibBasic
import Definitions.Def_HughesCSP_SS4TacticAesopDiv
import Definitions.Def_HughesCSP_SS4UpperBoundSieve
import Aesop.Frontend.Command
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
# LeanPool.SelbergSieve4.SieveLemmas
-/

noncomputable section

open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat Aux

/-- Data for a finite weighted sieve problem. -/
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

attribute [aesop safe (rule_sets := [Divisibility])] Sieve.prodPrimes_squarefree

attribute [arith_mult] Sieve.nu_mult

namespace Sieve

variable (s : Sieve)

local notation3 "ν" => Sieve.nu s

local notation3 "P" => Sieve.prodPrimes s

local notation3 "a" => Sieve.weights s

local notation3 "X" => Sieve.totalMass s

local notation3 "A" => Sieve.support s

/-- Weighted count of support elements divisible by `d`. -/
@[simp]
def multSum (d : ℕ) : ℝ :=
  ∑ n ∈ A, if d ∣ n then a n else 0

local notation3 "𝒜" => Sieve.multSum s

/-- Remainder term after subtracting the expected main term from `multSum`. -/
@[simp]
def rem (d : ℕ) : ℝ :=
  𝒜 d - ν d * X

local notation3 "R" => Sieve.rem s

/-- Weighted count of support elements coprime to the sieve modulus. -/
def siftedSum : ℝ :=
  ∑ d ∈ A, if Coprime P d then a d else 0

open scoped ArithmeticFunction

/-- Selberg local factor product used in the simple upper-bound sieve. -/
def selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - ν p))

local notation3 "g" => Sieve.selbergTerms s

/-- Expands `selbergTerms` as a product over the prime factors of `d`. -/
theorem selbergTerms_apply (d : ℕ) :
    g d = ν d * ∏ p ∈ d.primeFactors, 1/(1 - ν p) := by
  unfold selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply h]

/-- Main contribution of an upper-bound sieve weight. -/
def mainSum (μPlus : ℕ → ℝ) : ℝ :=
  ∑ d ∈ divisors P, μPlus d * ν d

/-- Error contribution of an upper-bound sieve weight. -/
def errSum (μPlus : ℕ → ℝ) : ℝ :=
  ∑ d ∈ divisors P, |μPlus d| * |R d|

section SieveLemmas

@[aesop forward safe (rule_sets := [Divisibility])]
theorem prodPrimes_ne_zero : P ≠ 0 :=
  Squarefree.ne_zero s.prodPrimes_squarefree

theorem nu_pos_of_dvd_prodPrimes {d : ℕ} (hd : d ∣ P) : 0 < ν d := by
  calc
    0 < ∏ p ∈ d.primeFactors, ν p := by
      apply prod_pos
      intro p hpd
      have hp_prime : p.Prime := by exact prime_of_mem_primeFactors hpd
      have hp_dvd : p ∣ P := (dvd_of_mem_primeFactors hpd).trans hd
      exact s.nu_pos_of_prime p hp_prime hp_dvd
    _ = ν d := prod_factors_of_mult ν s.nu_mult
      (Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree)

/-- Kronecker delta at `1`, valued in the reals. -/
def delta (n : ℕ) : ℝ := if n=1 then 1 else 0

local notation "δ" => delta

@[aesop safe]
theorem selbergTerms_pos (l : ℕ) (hl : l ∣ P) : 0 < g l := by
  rw [selbergTerms_apply]
  apply mul_pos
  · exact s.nu_pos_of_dvd_prodPrimes hl
  · apply prod_pos
    intro p hp
    rw [one_div_pos]
    have hp_prime : p.Prime := prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ P := (Nat.dvd_of_mem_primeFactors hp).trans hl
    linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]

theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative g := by
  unfold selbergTerms
  arith_mult

end SieveLemmas

section LambdaSquared

/-- Lambda-squared upper-bound weights generated from a function on divisors. -/
def _root_.HughesCSP.Sieve.lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0

theorem _root_.HughesCSP.Sieve.upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    UpperMoebius <| lambdaSquared weights := by
  dsimp [UpperMoebius, lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (HPow.hPow ((∑ d ∈ n.divisors, weights d)) 2) := by
    rw [sq, mul_sum, conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [←Aux.sum_intro]
    · ring
    · rw [mem_divisors, Nat.lcm_dvd_iff]
      exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg

end LambdaSquared

end Sieve

end

end HughesCSP
