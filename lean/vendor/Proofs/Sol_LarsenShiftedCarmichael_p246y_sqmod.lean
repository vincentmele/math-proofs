/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246y_sqmod`, Prove2Me theorem 26894f41-3201-5349-8469-46a51317da93
  https://prove2.me/theorems/26894f41-3201-5349-8469-46a51317da93
Submission ca69f6ab-76ec-4ca5-b602-ef248c16edd8 by vincentmele,
  submitted 2026-12-29 23:00 UTC, accepted 2026-12-29 23:01 UTC.
Statement by vincentmele, published 2026-12-29 22:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:01 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246y_sqmod`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace P257Y1

private lemma hensel_step (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (u r : ℤ) (e : ℕ) (he : 1 ≤ e)
    (hr : (ℓ : ℤ) ^ e ∣ u - r ^ 2) (hu : ¬ (ℓ : ℤ) ∣ u) : ∃ r' : ℤ, (ℓ : ℤ) ^ (e + 1) ∣ u - r' ^ 2 := by
  have hpℓ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hℓ
  have hℓr : ¬ (ℓ : ℤ) ∣ r := by
    intro h
    apply hu
    have h1 : (ℓ : ℤ) ∣ u - r ^ 2 := (dvd_pow_self (ℓ : ℤ) (by omega)).trans hr
    have h2 : (ℓ : ℤ) ∣ r ^ 2 := dvd_pow h (by norm_num)
    have := dvd_add h1 h2
    simpa using this
  have hℓ2' : ¬ (ℓ : ℤ) ∣ 2 := by
    intro h
    have : ℓ ∣ 2 := by exact_mod_cast h
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 this)
  have hc : IsCoprime (ℓ : ℤ) (2 * r) :=
    IsCoprime.mul_right (hpℓ.irreducible.coprime_iff_not_dvd.2 hℓ2') (hpℓ.irreducible.coprime_iff_not_dvd.2 hℓr)
  obtain ⟨y, x, hxy⟩ := hc
  obtain ⟨d, hd⟩ := hr
  refine ⟨r + x * d * (ℓ : ℤ) ^ e, ?_⟩
  have key : u - (r + x * d * (ℓ : ℤ) ^ e) ^ 2 =
      (ℓ : ℤ) ^ (e + 1) * (d * y) - (x * d) ^ 2 * (ℓ : ℤ) ^ (2 * e) := by
    have h1 : u - r ^ 2 = (ℓ : ℤ) ^ e * d := hd
    have h2 : 2 * r * x = 1 - y * ℓ := by linarith
    have h3 : (ℓ : ℤ) ^ (2 * e) = (ℓ : ℤ) ^ e * (ℓ : ℤ) ^ e := by rw [two_mul, pow_add]
    have h4 : (ℓ : ℤ) ^ (e + 1) = (ℓ : ℤ) ^ e * ℓ := pow_succ _ _
    rw [h3, h4]
    have : u = r ^ 2 + (ℓ : ℤ) ^ e * d := by linarith
    rw [this]
    have h5 : 2 * r * (x * d * (ℓ : ℤ) ^ e) = (ℓ : ℤ) ^ e * d * (1 - y * ℓ) := by
      calc 2 * r * (x * d * (ℓ : ℤ) ^ e) = (2 * r * x) * d * (ℓ : ℤ) ^ e := by ring
        _ = (1 - y * ℓ) * d * (ℓ : ℤ) ^ e := by rw [h2]
        _ = (ℓ : ℤ) ^ e * d * (1 - y * ℓ) := by ring
    nlinarith [h5]
  rw [key]
  apply dvd_sub (dvd_mul_right _ _)
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

private lemma sq_prime_pow (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (u : ℤ) (hu : jacobiSym u ℓ = 1) :
    ∀ e : ℕ, 1 ≤ e → ∃ r : ℤ, (ℓ : ℤ) ^ e ∣ u - r ^ 2 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hnd : ¬ (ℓ : ℤ) ∣ u := by
    intro h
    have : jacobiSym u ℓ = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hℓ.ne_zero, ?_⟩
      intro h1
      have h2 : ℓ ∣ Int.gcd u ℓ := Int.dvd_gcd h (dvd_refl (ℓ : ℤ))
      rw [h1] at h2
      exact hℓ.one_lt.ne' (Nat.dvd_one.1 h2)
    rw [hu] at this; exact one_ne_zero this
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hu
    refine ⟨(r.val : ℤ), ?_⟩
    have : ((u - (r.val : ℤ) ^ 2 : ℤ) : ZMod ℓ) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, hr]; ring
    rw [pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  | succ n hn ih =>
    obtain ⟨r, hr⟩ := ih
    exact hensel_step ℓ hℓ hℓ2 u r n hn hr hnd

private lemma isSquare_prime_pow (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (u : ℤ) (hu : jacobiSym u ℓ = 1)
    (e : ℕ) (he : 1 ≤ e) : IsSquare ((u : ℤ) : ZMod (ℓ ^ e)) := by
  obtain ⟨r, hr⟩ := sq_prime_pow ℓ hℓ hℓ2 u hu e he
  refine ⟨(r : ZMod (ℓ ^ e)), ?_⟩
  have : ((u - r ^ 2 : ℤ) : ZMod (ℓ ^ e)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hr
  push_cast at this
  rw [sub_eq_zero] at this
  rw [this]; ring

private lemma isSquare_mul (m n : ℕ) (hmn : Nat.Coprime m n) (u : ℤ) (h1 : IsSquare ((u : ℤ) : ZMod m))
    (h2 : IsSquare ((u : ℤ) : ZMod n)) : IsSquare ((u : ℤ) : ZMod (m * n)) := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  let cr := ZMod.chineseRemainder hmn
  refine ⟨cr.symm (a, b), ?_⟩
  apply cr.injective
  rw [map_mul, RingEquiv.apply_symm_apply]
  have : cr ((u : ℤ) : ZMod (m * n)) = (((u : ℤ) : ZMod m), ((u : ℤ) : ZMod n)) := by
    rw [map_intCast]; rfl
  rw [this]
  ext
  · simp [ha]
  · simp [hb]

private theorem sqmod (M : ℕ) (hM : Odd M) (u : ℤ)
    (hu : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → jacobiSym u ℓ = 1) : IsSquare ((u : ZMod M)) := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hM (by decide)
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_pow p n hp hn =>
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even (2 ^ n) := (Nat.even_pow.2 ⟨even_two, hn.ne'⟩)
      exact (Nat.not_even_iff_odd.2 hM) this
    exact isSquare_prime_pow p hp hp2 u (hu p hp (dvd_pow_self p hn.ne')) n hn
  | coprime a b ha hb hab iha ihb =>
    have hodd := Nat.odd_mul.1 hM
    exact isSquare_mul a b hab u (iha hodd.1 (fun ℓ hℓ hd => hu ℓ hℓ (hd.trans (dvd_mul_right a b))))
      (ihb hodd.2 (fun ℓ hℓ hd => hu ℓ hℓ (hd.trans (dvd_mul_left b a))))

end P257Y1

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246y_sqmod (M : ℕ) (hM : Odd M) (u : ℤ)
    (hu : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → jacobiSym u ℓ = 1) : IsSquare ((u : ZMod M)) :=
  P257Y1.sqmod M hM u hu
