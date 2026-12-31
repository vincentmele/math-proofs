/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_JointResidue1145`, Prove2Me definition eb275b17-08b0-5266-8c88-c732293ba9bd
  https://prove2.me/api/v1/definitions/eb275b17-08b0-5266-8c88-c732293ba9bd
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:41 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SelbergPackStmt
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
# unit probe: a mixed-density joint sieve as an `SelbergPack.SelbergSieve` (local, not frozen)

Generic finite residue sieve: `S` a finite set of primes, `Ω p : Finset (ZMod p)` the forbidden
classes at `p`. The integers `n ∈ (Y1, Y2]` are pushed to `F n = ∏_{p ∈ S, n mod p ∈ Ω p} p`, with
fibre weights, so that `d ∣ F n ↔ ∀ p ∣ d, n mod p ∈ Ω p` for `d ∣ ∏ S`. Density
`ν = prodPrimeFactors (|Ω p| / p)`. The remainder satisfies `|rem d| ≤ ∏_{p ∣ d} |Ω p|` (CRT).
-/

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

noncomputable section

namespace JointResidue1145

/-- Mathlib alone: a product of distinct primes is squarefree. -/
theorem product_squarefree (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) (fun p hp => (hS p hp).squarefree)
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq

/-- The residues modulo `∏ T` lying in `Ω p` modulo every prime `p ∈ T`. -/
def crtSet (T : Finset ℕ) (Ω : (p : ℕ) → Finset (ZMod p)) : Finset ℕ :=
  (range (∏ p ∈ T, p)).filter (fun r => ∀ p ∈ T, ((r : ℕ) : ZMod p) ∈ Ω p)

/-- The image map: the product of the primes of `S` at which `n` is in a forbidden class. -/
def F (S : Finset ℕ) (Ω : (p : ℕ) → Finset (ZMod p)) (n : ℕ) : ℕ :=
  ∏ p ∈ S.filter (fun p => ((n : ℕ) : ZMod p) ∈ Ω p), p

/-- The density: `ν(d) = ∏_{p ∣ d} |Ω p| / p`. -/
def nuFun (Ω : (p : ℕ) → Finset (ZMod p)) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => ((Ω p).card : ℝ) / p)

theorem prime_mem_of_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq]

/-- The joint residue sieve as an `SelbergPack.SelbergSieve`, level `D`. -/
def residueSieve (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) : SelbergPack.SelbergSieve where
  support := (Ioc Y1 Y2).image (F S Ω)
  prodPrimes := ∏ p ∈ S, p
  prodPrimes_squarefree := product_squarefree S hS
  weights := fun m => (((Ioc Y1 Y2).filter (fun n => F S Ω n = m)).card : ℝ)
  weights_nonneg := fun _ => Nat.cast_nonneg _
  totalMass := ((Y2 - Y1 : ℕ) : ℝ)
  nu := nuFun Ω
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp hdvd
    have hpS := prime_mem_of_dvd hS hp hdvd
    simp only [nuFun, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      prod_singleton]
    exact div_pos (by exact_mod_cast hpos p hpS) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hdvd
    have hpS := prime_mem_of_dvd hS hp hdvd
    simp only [nuFun, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      prod_singleton]
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast hlt p hpS
  level := D
  one_le_level := hD

end JointResidue1145

end

end HughesCSP
