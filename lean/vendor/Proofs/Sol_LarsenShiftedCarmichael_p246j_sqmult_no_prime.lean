/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246j_sqmult_no_prime`, Prove2Me theorem e44e7ff7-8015-566f-88dd-b7cabadad58b
  https://prove2.me/theorems/e44e7ff7-8015-566f-88dd-b7cabadad58b
Submission 5138661b-8619-4dfd-9f37-0cc5f776d70a by vincentmele,
  submitted 2026-12-30 18:26 UTC, accepted 2026-12-30 18:27 UTC.
Statement by vincentmele, published 2026-12-30 18:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_no_prime`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq

open LarsenShiftedCarmichael

namespace P246j

/-- For an odd prime `p ≥ 3`, `M_p = (p - a)/2`. -/
private theorem mm_prime (a : ℤ) (ha : a = 1 ∨ a = -1) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpodd : Odd p) : 2 * (multModulus a p : ℤ) = (p : ℤ) - a := by
  have hp1 : p ≠ 1 := hp.one_lt.ne'
  have hl : lambdaA a p = ((p : ℤ) - a).natAbs := by
    simp only [lambdaA, if_neg hp1, hp.primeFactors, Finset.lcm_singleton, normalize_eq]
  have hev : 2 ∣ ((p : ℤ) - a).natAbs := by
    obtain ⟨k, hk⟩ := hpodd
    rcases ha with rfl | rfl <;> omega
  have hpos : 0 < (p : ℤ) - a := by rcases ha with rfl | rfl <;> omega
  unfold multModulus
  rw [hl]
  omega

/-- A prime `p` with the data of Definition 260.1 is a square multiplier. -/
private theorem sq_prime (a b : ℤ) (ha : a = 1 ∨ a = -1) (p : ℕ) (hp : p.Prime)
    (h4 : (p : ℤ) ≡ a + 2 [ZMOD 4]) (hpb : ¬ (p : ℤ) ∣ b) (hE : ¬ InE (b * p))
    (M : ℕ) (hM : multModulus a p = M) (hg : Int.gcd M (b * p) = 1)
    (hsq : IsSquare ((b : ZMod M) * ((p : ZMod M))⁻¹)) : SquareMultiplier a b p := by
  subst hM
  have hodd : Odd p := by
    have h : (p : ℤ) % 4 = (a + 2) % 4 := h4
    rcases ha with rfl | rfl <;> exact Nat.odd_iff.2 (by omega)
  refine ⟨hp.pos, hp.squarefree, hodd, ?_, hg, hsq, hE⟩
  intro r hr
  rw [hp.primeFactors, Finset.mem_singleton] at hr
  rw [hr]
  exact ⟨hpb, h4⟩

private theorem notE_mul (b : ℤ) (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hpb : ¬ (p : ℤ) ∣ b) :
    ¬ InE (b * p) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rintro ⟨t, -, h | h⟩
  · have h1 : (p : ℤ) ∣ t ^ 2 := ⟨-b, by linear_combination h⟩
    obtain ⟨k, hk⟩ := hpz.dvd_of_dvd_pow h1
    apply hpb
    have h2 : b * p = (-((p : ℤ) * k ^ 2)) * p := by rw [h, hk]; ring
    have h3 := mul_right_cancel₀ hp0 h2
    exact ⟨-(k ^ 2), by rw [h3]; ring⟩
  · have h1 : (p : ℤ) ∣ 3 * t ^ 2 := ⟨-b, by linear_combination h⟩
    rcases hpz.dvd_or_dvd h1 with h3 | h3
    · have h4 : p ∣ 3 := by exact_mod_cast h3
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h4)
    · obtain ⟨k, hk⟩ := hpz.dvd_of_dvd_pow h3
      apply hpb
      have h2 : b * p = (-3 * ((p : ℤ) * k ^ 2)) * p := by rw [h, hk]; ring
      have h4 := mul_right_cancel₀ hp0 h2
      exact ⟨-3 * k ^ 2, by rw [h4]; ring⟩

private theorem not_dvd_b1 (t p : ℕ) (hp : p.Prime) (hpt : t < p) (ht : 0 < t) :
    ¬ (p : ℤ) ∣ -(t : ℤ) ^ 2 := by
  intro h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h1 : (p : ℤ) ∣ (t : ℤ) ^ 2 := (dvd_neg).1 h
  have h2 : (p : ℤ) ∣ (t : ℤ) := hpz.dvd_of_dvd_pow h1
  have h3 : p ∣ t := Int.natCast_dvd_natCast.1 h2
  exact absurd (Nat.le_of_dvd ht h3) (by omega)

private theorem not_dvd_b3 (t p : ℕ) (hp : p.Prime) (hpt : t < p) (hp3 : p ≠ 3) (ht : 0 < t) :
    ¬ (p : ℤ) ∣ -3 * (t : ℤ) ^ 2 := by
  intro h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h1 : (p : ℤ) ∣ 3 * (t : ℤ) ^ 2 := by
    rw [neg_mul, dvd_neg] at h
    exact h
  rcases hpz.dvd_or_dvd h1 with h2 | h2
  · have h4 : p ∣ 3 := by exact_mod_cast h2
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h4)
  · have h3 : p ∣ t := Int.natCast_dvd_natCast.1 (hpz.dvd_of_dvd_pow h2)
    exact absurd (Nat.le_of_dvd ht h3) (by omega)

private theorem cop_lt (M p : ℕ) (hp : p.Prime) (h0 : 0 < M) (hlt : M < p) : IsCoprime (M : ℤ) (p : ℤ) :=
  Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt h0 hlt)).symm

private theorem jac_sq (ℓ : ℕ) (hℓ : ℓ.Prime) (u w : ℤ) (hw : ¬ (ℓ : ℤ) ∣ w) (h : u ≡ w ^ 2 [ZMOD ℓ]) :
    jacobiSym u ℓ = 1 := by
  have hc : IsCoprime (ℓ : ℤ) w :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hℓ).irreducible).2 hw
  rw [jacobiSym.mod_left' h]
  exact jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.1 hc.symm)

private theorem not_dvd_of_cop (ℓ : ℕ) (hℓ : ℓ.Prime) (M : ℕ) (x : ℤ) (hM : ℓ ∣ M) (hc : IsCoprime (M : ℤ) x) :
    ¬ (ℓ : ℤ) ∣ x := by
  intro hx
  have hu : IsUnit (ℓ : ℤ) := hc.isUnit_of_dvd' (Int.natCast_dvd_natCast.2 hM) hx
  have h2 := hℓ.two_le
  rcases Int.isUnit_iff.1 hu with h | h <;> omega

private theorem sq_of_mul (M p : ℕ) (b : ℤ) (hcop : Nat.Coprime p M)
    (h : IsSquare (((b * p : ℤ)) : ZMod M)) : IsSquare ((b : ZMod M) * ((p : ZMod M))⁻¹) := by
  obtain ⟨w, hw⟩ := h
  push_cast at hw
  have h1 : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one p hcop
  refine ⟨w * (p : ZMod M)⁻¹, ?_⟩
  calc (b : ZMod M) * (p : ZMod M)⁻¹
      = ((b : ZMod M) * p) * ((p : ZMod M)⁻¹ * (p : ZMod M)⁻¹) := by
        linear_combination (-(b : ZMod M) * (p : ZMod M)⁻¹) * h1
    _ = (w * (p : ZMod M)⁻¹) * (w * (p : ZMod M)⁻¹) := by rw [hw]; ring

end P246j

namespace P246j

private theorem mod3_of_primes (n : ℕ) (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ % 3 = 1) : n % 3 = 1 := by
  induction n using Nat.recOnMul with
  | zero =>
    have := h 2 Nat.prime_two (dvd_zero 2)
    omega
  | one => rfl
  | prime p hp => exact h p hp dvd_rfl
  | mul a b iha ihb =>
    have ha := iha (fun ℓ hℓ hd => h ℓ hℓ (hd.mul_right b))
    have hb := ihb (fun ℓ hℓ hd => h ℓ hℓ (hd.mul_left a))
    rw [Nat.mul_mod, ha, hb]

private theorem three_mod (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) (x : ZMod ℓ)
    (hx : x ^ 2 = -3) : ℓ % 3 = 1 := by
  haveI := Fact.mk hℓ
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1
      ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ 2).1 h'))
  have h3 : (3 : ZMod ℓ) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
    exact hℓ3 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).1
      ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ 3).1 h'))
  set ω : ZMod ℓ := (x - 1) * 2⁻¹ with hω
  have h2ω : 2 * ω = x - 1 := by
    rw [hω]
    calc 2 * ((x - 1) * 2⁻¹) = (x - 1) * (2 * 2⁻¹) := by ring
      _ = x - 1 := by rw [mul_inv_cancel₀ h2, mul_one]
  have h4 : (4 : ZMod ℓ) ≠ 0 := by
    have : (4 : ZMod ℓ) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    have : (4 : ZMod ℓ) * (ω ^ 2 + ω + 1) = 0 := by
      linear_combination (2 * ω + (x - 1) + 2) * h2ω + hx
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h4
    · exact h
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω2
  have hω1 : ω ≠ 1 := by
    intro h
    rw [h] at hω2
    apply h3
    linear_combination hω2
  have hω0 : ω ≠ 0 := by
    intro h
    rw [h] at hω3
    norm_num at hω3
  have hord : orderOf ω = 3 := orderOf_eq_prime hω3 hω1
  have hdvd := ZMod.orderOf_dvd_card_sub_one hω0
  rw [hord] at hdvd
  have := hℓ.two_le
  omega

private theorem noprime (t : ℕ) (ht : Odd t) (r : ℕ) (hr : r.Prime) :
    ¬ SquareMultiplier 1 (-3 * (t : ℤ) ^ 2) r := by
  rintro ⟨hr0, hsqf, hrodd, hcond, hg, hsq, hE⟩
  have ht0 : 0 < t := ht.pos
  obtain ⟨hrb, hr4⟩ := hcond r (by rw [hr.primeFactors]; exact Finset.mem_singleton_self r)
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    obtain ⟨k, hk⟩ := hrodd
    omega
  obtain ⟨M, hM⟩ : ∃ M, multModulus 1 r = M := ⟨_, rfl⟩
  rw [hM] at hg hsq
  have h2 : 2 * (M : ℤ) = (r : ℤ) - 1 := by
    have := mm_prime 1 (Or.inl rfl) r hr hr3 hrodd
    rw [hM] at this
    exact this
  have hr4' : (r : ℤ) % 4 = 3 := by
    have : (r : ℤ) % 4 = (1 + 2) % 4 := hr4
    omega
  have hModd : M % 2 = 1 := by omega
  have hMcop : IsCoprime (M : ℤ) (-3 * (t : ℤ) ^ 2 * r) := Int.isCoprime_iff_gcd_eq_one.2 hg
  have hMr : IsCoprime (M : ℤ) (r : ℤ) := hMcop.of_mul_right_right
  have hM3a : IsCoprime (M : ℤ) (-3 * (t : ℤ) ^ 2) := hMcop.of_mul_right_left
  have hM3' : IsCoprime (M : ℤ) 3 := by
    have := (hM3a.of_mul_right_left).neg_right
    simpa using this
  have hMt : IsCoprime (M : ℤ) (t : ℤ) :=
    (IsCoprime.pow_right_iff (by norm_num : 0 < 2)).1 hM3a.of_mul_right_right
  have key : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → ℓ % 3 = 1 := by
    intro ℓ hℓ hℓM
    have hℓ2 : ℓ ≠ 2 := by
      rintro rfl
      omega
    have hℓ3 : ℓ ≠ 3 := by
      intro h
      have := not_dvd_of_cop ℓ hℓ M 3 hℓM hM3'
      subst h
      exact this (by norm_num)
    have hℓt : ¬ (ℓ : ℤ) ∣ t := not_dvd_of_cop ℓ hℓ M (t : ℤ) hℓM hMt
    haveI := Fact.mk hℓ
    obtain ⟨z, hz⟩ := hsq
    have hz' := congrArg (ZMod.castHom hℓM (ZMod ℓ)) hz
    have hyr : (r : ZMod M) * (r : ZMod M)⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one r (Nat.isCoprime_iff_coprime.1 hMr.symm)
    have hyr' := congrArg (ZMod.castHom hℓM (ZMod ℓ)) hyr
    have hr1 : (r : ZMod ℓ) = 1 := by
      have h5 : ((((r : ℤ) - 1 : ℤ)) : ZMod ℓ) = 0 := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ?_
        rw [← h2]
        exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 hℓM) 2
      push_cast at h5
      linear_combination h5
    simp only [map_mul, map_natCast, map_one, hr1, one_mul] at hyr'
    simp only [map_mul, map_intCast, hyr', mul_one] at hz'
    have ht0' : (t : ZMod ℓ) ≠ 0 := by
      intro h
      apply hℓt
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
      exact_mod_cast h
    have hphz : (ZMod.castHom hℓM (ZMod ℓ) z) ^ 2 = -3 * (t : ZMod ℓ) ^ 2 := by
      rw [sq, ← hz']
      push_cast
      ring
    refine three_mod ℓ hℓ hℓ2 hℓ3 (ZMod.castHom hℓM (ZMod ℓ) z * (t : ZMod ℓ)⁻¹) ?_
    rw [mul_pow, hphz]
    field_simp
  have hM3 := mod3_of_primes M key
  have hr3d : 3 ∣ r := by omega
  have hr_eq : r = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).1 hr3d).symm
  apply hrb
  rw [hr_eq]
  exact ⟨-(t : ℤ) ^ 2, by push_cast; ring⟩

end P246j


theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_no_prime (s : ℤ) (hs : Odd s) (r : ℕ) (hr : r.Prime) :
    ¬ SquareMultiplier 1 (-3 * s ^ 2) r := by
  have h := P246j.noprime s.natAbs (Int.natAbs_odd.2 hs) r hr
  rwa [Int.natAbs_sq] at h
