/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_fiber`, Prove2Me theorem 33857058-5c6b-5eca-99aa-b58463f025fb
  https://prove2.me/theorems/33857058-5c6b-5eca-99aa-b58463f025fb
Submission 4093122c-b47f-40df-9c99-06175f3b89c8 by vincentmele,
  submitted 2026-12-30 02:20 UTC, accepted 2026-12-30 02:21 UTC.
Statement by vincentmele, published 2026-12-30 02:12 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_fiber`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Counting the products `2pk'`

The maps `k' ↦ 2pk'` are injective, so `Σ_p |S_p|` counts the pairs `(p, n)` with `n = 2pk'` in the union; a value
`n ≤ x` is attained for at most `log n / log z ≤ log x / log z` primes `p > z`, all of which divide `n`.
-/

namespace P246uFiber

open Finset

private lemma card_prime_dvd_le (P : Finset ℕ) (Z : ℝ) (hZ : 1 < Z) (hP : ∀ p ∈ P, p.Prime ∧ Z < p) (q : ℕ)
    (hq : 1 ≤ q) : ((P.filter fun p => p ∣ q).card : ℝ) * Real.log Z ≤ Real.log q := by
  set S := P.filter fun p => p ∣ q with hS
  have hsub : S ⊆ q.primeFactors := by
    intro p hp
    rw [hS, Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.2 ⟨(hP p hp.1).1, hp.2, by omega⟩
  have hdvd : ∏ p ∈ S, p ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd q)
  have hle : (∏ p ∈ S, p : ℕ) ≤ q := Nat.le_of_dvd (by omega) hdvd
  have hZpow : Z ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => by linarith)
    intro p hp
    exact le_of_lt (hP p (Finset.mem_filter.1 hp).1).2
  have hprodR : (∏ p ∈ S, (p : ℝ)) ≤ q := by
    have : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ q := by exact_mod_cast hle
    rwa [Nat.cast_prod] at this
  have hZ0 : 0 < Z := by linarith
  have h1 : Real.log (Z ^ S.card) ≤ Real.log q :=
    Real.log_le_log (by positivity) (hZpow.trans hprodR)
  rw [Real.log_pow] at h1
  exact h1

end P246uFiber

open P246uFiber Finset in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_fiber (x z : ℝ) (hz : 1 < z) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ z < p)
    (S : ℕ → Finset ℕ) (hS : ∀ p ∈ P, ∀ k' ∈ S p, 1 ≤ k' ∧ ((2 * p * k' : ℕ) : ℝ) ≤ x) :
    ∑ p ∈ P, ((S p).card : ℝ) ≤
      (Real.log x / Real.log z) * ((P.biUnion fun p => (S p).image fun k' => 2 * p * k').card : ℝ) := by
  have hlogz : 0 < Real.log z := Real.log_pos hz
  set U := P.biUnion fun p => (S p).image fun k' => 2 * p * k' with hU
  have himg : ∀ p ∈ P, ((S p).image fun k' => 2 * p * k').card = (S p).card := by
    intro p hp
    apply Finset.card_image_of_injective
    intro a b h
    have hp0 : 0 < 2 * p := by have := (hP p hp).1.pos; omega
    exact Nat.eq_of_mul_eq_mul_left hp0 h
  have hdouble : ∑ p ∈ P, ((S p).card : ℝ) =
      ∑ n ∈ U, ((P.filter fun p => n ∈ (S p).image fun k' => 2 * p * k').card : ℝ) := by
    have e1 : ∑ p ∈ P, ((S p).card : ℝ) =
        ∑ p ∈ P, ∑ n ∈ U, (if n ∈ (S p).image (fun k' => 2 * p * k') then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl; intro p hp
      rw [Finset.sum_boole, ← himg p hp]
      congr 2
      ext n
      simp only [Finset.mem_filter]
      constructor
      · intro hn
        exact ⟨Finset.mem_biUnion.2 ⟨p, hp, hn⟩, hn⟩
      · exact fun h => h.2
    rw [e1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.sum_boole]
  rw [hdouble]
  -- each `n ∈ U` is hit by at most `log x / log z` primes
  have hbound : ∀ n ∈ U, ((P.filter fun p => n ∈ (S p).image fun k' => 2 * p * k').card : ℝ) ≤
      Real.log x / Real.log z := by
    intro n hn
    rw [hU, Finset.mem_biUnion] at hn
    obtain ⟨p₀, hp₀, hn₀⟩ := hn
    rw [Finset.mem_image] at hn₀
    obtain ⟨k₀, hk₀, rfl⟩ := hn₀
    obtain ⟨hk1, hkx⟩ := hS p₀ hp₀ k₀ hk₀
    have hn1 : 1 ≤ 2 * p₀ * k₀ := Nat.mul_pos (Nat.mul_pos two_pos (hP p₀ hp₀).1.pos) hk1
    have hsub : (P.filter fun p => 2 * p₀ * k₀ ∈ (S p).image fun k' => 2 * p * k') ⊆
        P.filter fun p => p ∣ 2 * p₀ * k₀ := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_image] at hp
      rw [Finset.mem_filter]
      obtain ⟨hpP, k', _, hk'⟩ := hp
      exact ⟨hpP, ⟨2 * k', by rw [← hk']; ring⟩⟩
    have hc := card_prime_dvd_le P z hz hP _ hn1
    have hln : Real.log ((2 * p₀ * k₀ : ℕ) : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hn1) hkx
    rw [le_div_iff₀ hlogz]
    have : ((P.filter fun p => 2 * p₀ * k₀ ∈ (S p).image fun k' => 2 * p * k').card : ℝ) ≤
        ((P.filter fun p => p ∣ 2 * p₀ * k₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    nlinarith
  calc ∑ n ∈ U, ((P.filter fun p => n ∈ (S p).image fun k' => 2 * p * k').card : ℝ)
      ≤ ∑ n ∈ U, Real.log x / Real.log z := Finset.sum_le_sum hbound
    _ = (Real.log x / Real.log z) * U.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
