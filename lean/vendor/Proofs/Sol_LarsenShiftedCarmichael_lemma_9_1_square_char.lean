/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_9_1_square_char`, Prove2Me theorem 087c3079-9e09-5236-b353-14ec94c18c8c
  https://prove2.me/theorems/087c3079-9e09-5236-b353-14ec94c18c8c
Submission d6d29164-ebfb-4efa-a7a8-75ccf2ed7e8e by vincentmele,
  submitted 2026-12-29 18:45 UTC, accepted 2026-12-29 18:46 UTC.
Statement by vincentmele, published 2026-12-29 18:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_1_square_char`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P257E1

/-- If `q - 1 ∣ N` for every prime `q` dividing the squarefree `L`, then `N` kills every unit mod `L`. -/
private theorem units_pow_eq_one_of_primes (L N : ℕ) (hL : Squarefree L)
    (hN : ∀ q ∈ L.primeFactors, q - 1 ∣ N) (u : (ZMod L)ˣ) : u ^ N = 1 := by
  have hL0 : L ≠ 0 := hL.ne_zero
  have : NeZero L := ⟨hL0⟩
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (u : ZMod L)
  have key : ∀ q ∈ L.primeFactors, (q : ℤ) ∣ x ^ N - 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqL : q ∣ L := Nat.dvd_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hqp⟩
    have hunit : IsUnit ((x : ZMod q)) := by
      have := u.isUnit.map (ZMod.castHom hqL (ZMod q))
      rwa [← hx, map_intCast] at this
    have hne : (x : ZMod q) ≠ 0 := hunit.ne_zero
    obtain ⟨k, hk⟩ := hN q hq
    have h1 : (x : ZMod q) ^ N = 1 := by
      rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow]
    have h2 : ((x ^ N - 1 : ℤ) : ZMod q) = 0 := by
      push_cast
      rw [h1, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 h2
  have hdvd : (L : ℤ) ∣ x ^ N - 1 := by
    have hprod : (L : ℤ) = ∏ q ∈ L.primeFactors, (q : ℤ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hL]
    rw [hprod]
    refine Finset.prod_dvd_of_coprime ?_ key
    intro a ha b hb hab
    have ha' := Nat.prime_of_mem_primeFactors (by simpa using ha)
    have hb' := Nat.prime_of_mem_primeFactors (by simpa using hb)
    have : Nat.Coprime a b := (Nat.coprime_primes ha' hb').2 hab
    exact Nat.isCoprime_iff_coprime.2 this
  have h3 : ((x ^ N - 1 : ℤ) : ZMod L) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).2 hdvd
  have h4 : (u : ZMod L) ^ N = 1 := by
    rw [← hx]
    push_cast at h3
    exact sub_eq_zero.1 h3
  exact Units.ext (by simpa using h4)

private theorem powtriple {α β γ : Type*} [Monoid α] [Monoid β] [Monoid γ] (a : α) (b : β) (x : γ) (n : ℕ) :
    (a, b, x) ^ n = (a ^ n, b ^ n, x ^ n) := rfl

private theorem odd_prod_half (S : Finset ℕ) (h : ∀ q ∈ S, q % 4 = 3) :
    Odd (∏ q ∈ S, (q - 1) / 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : Odd ((a - 1) / 2) := by
      have := h a (Finset.mem_insert_self a s)
      rw [Nat.odd_iff]; omega
    exact h1.mul (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

end P257E1

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_1_square_char (L₁ L₂ ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (hL₁ : Squarefree L₁)
    (hL₂ : Squarefree L₂) (h3 : ∀ q ∈ (L₁ * L₂).primeFactors, q % 4 = 3)
    (χ : ((ZMod L₁)ˣ × (ZMod L₂)ˣ × Multiplicative (ZMod ℓ₀)) →* ℂ)
    (c : ℕ) (hc : c ≡ 1 [MOD 2 ^ padicValNat 2 ℓ₀]) (hc' : ℓ₀ / 2 ^ padicValNat 2 ℓ₀ ∣ c)
    (hζ : χ (1, 1, Multiplicative.ofAdd (c : ZMod ℓ₀)) ^ 2 ≠ 1)
    (u₁ : (ZMod L₁)ˣ) (u₂ : (ZMod L₂)ˣ) :
    χ (u₁, u₂, Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  have hL₁0 : L₁ ≠ 0 := hL₁.ne_zero
  have hL₂0 : L₂ ≠ 0 := hL₂.ne_zero
  set K : ℕ := ∏ q ∈ (L₁ * L₂).primeFactors, (q - 1) / 2 with hK
  have hKodd : Odd K := P257E1.odd_prod_half _ h3
  have hdiv : ∀ q ∈ (L₁ * L₂).primeFactors, q - 1 ∣ 2 * K := by
    intro q hq
    have hq3 := h3 q hq
    have h2 : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [h2]
    exact Nat.mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem _ hq)
  have hu₁ : u₁ ^ (2 * K) = 1 := by
    refine P257E1.units_pow_eq_one_of_primes L₁ _ hL₁ (fun q hq => hdiv q ?_) u₁
    rw [Nat.primeFactors_mul hL₁0 hL₂0]; exact Finset.mem_union_left _ hq
  have hu₂ : u₂ ^ (2 * K) = 1 := by
    refine P257E1.units_pow_eq_one_of_primes L₂ _ hL₂ (fun q hq => hdiv q ?_) u₂
    rw [Nat.primeFactors_mul hL₁0 hL₂0]; exact Finset.mem_union_right _ hq
  set ζ : ℂ := χ (1, 1, Multiplicative.ofAdd (c : ZMod ℓ₀)) with hζdef
  -- ζ ^ (2K) = 1
  have e1 : ζ ^ (2 * K) = 1 := by
    have hpow : (u₁, u₂, Multiplicative.ofAdd (1 : ZMod ℓ₀)) ^ (2 * K * c) =
        (1, 1, Multiplicative.ofAdd (c : ZMod ℓ₀)) ^ (2 * K) := by
      rw [P257E1.powtriple, P257E1.powtriple, one_pow, one_pow, pow_mul, hu₁, one_pow, pow_mul, hu₂,
        one_pow, ← ofAdd_nsmul, ← ofAdd_nsmul]
      congr 2
      simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one]
    have := congrArg χ hpow
    rw [map_pow, map_pow, h, one_pow] at this
    rw [hζdef]; exact this.symm
  -- ζ ^ (2 ^ (v+1)) = 1
  have e2 : ζ ^ (2 ^ (padicValNat 2 ℓ₀ + 1)) = 1 := by
    have hd : ℓ₀ ∣ 2 ^ (padicValNat 2 ℓ₀ + 1) * c := by
      obtain ⟨w, hw⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 ℓ₀ ∣ ℓ₀)
      generalize padicValNat 2 ℓ₀ = v at hw hc' ⊢
      have hw' : ℓ₀ / 2 ^ v = w := by
        rw [hw, Nat.mul_div_cancel_left]; positivity
      rw [hw'] at hc'
      obtain ⟨z, hz⟩ := hc'
      refine ⟨2 * z, ?_⟩
      rw [hz, pow_succ]
      calc 2 ^ v * 2 * (w * z) = (2 ^ v * w) * (2 * z) := by ring
        _ = ℓ₀ * (2 * z) := by rw [← hw]
    have hz : ((2 ^ (padicValNat 2 ℓ₀ + 1) * c : ℕ) : ZMod ℓ₀) = 0 :=
      (ZMod.natCast_eq_zero_iff _ ℓ₀).2 hd
    have hpow : (1, 1, Multiplicative.ofAdd (c : ZMod ℓ₀)) ^ (2 ^ (padicValNat 2 ℓ₀ + 1)) =
        (1 : (ZMod L₁)ˣ × (ZMod L₂)ˣ × Multiplicative (ZMod ℓ₀)) := by
      rw [P257E1.powtriple, one_pow, one_pow, ← ofAdd_nsmul]
      have : (2 ^ (padicValNat 2 ℓ₀ + 1) • (c : ZMod ℓ₀)) = 0 := by
        rw [nsmul_eq_mul]
        push_cast at hz ⊢
        exact hz
      rw [this]; rfl
    have := congrArg χ hpow
    rw [map_pow, map_one] at this
    rw [hζdef]; exact this
  have hcop : Nat.Coprime (2 ^ padicValNat 2 ℓ₀) K := by
    refine Nat.Coprime.pow_left _ ?_
    exact Nat.coprime_two_left.2 hKodd
  have hg : Nat.gcd (2 * K) (2 ^ (padicValNat 2 ℓ₀ + 1)) = 2 := by
    rw [pow_succ, mul_comm (2 ^ padicValNat 2 ℓ₀) 2, Nat.gcd_mul_left,
      Nat.Coprime.gcd_eq_one hcop.symm, mul_one]
  have e3 : ζ ^ 2 = 1 := by
    have := (pow_gcd_eq_one (a := ζ) (m := 2 * K) (n := 2 ^ (padicValNat 2 ℓ₀ + 1))).2 ⟨e1, e2⟩
    rwa [hg] at this
  exact hζ e3
