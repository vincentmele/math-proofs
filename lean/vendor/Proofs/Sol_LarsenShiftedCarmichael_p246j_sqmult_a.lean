/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246j_sqmult_a`, Prove2Me theorem 4b9a7b0b-0d50-5aad-9c52-13bb9c2dbc89
  https://prove2.me/theorems/4b9a7b0b-0d50-5aad-9c52-13bb9c2dbc89
Submission 38e314c7-d9c2-4b9c-8ed8-96253bb29777 by vincentmele,
  submitted 2026-12-30 18:15 UTC, accepted 2026-12-30 18:17 UTC.
Statement by vincentmele, published 2026-12-30 18:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_a`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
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

private theorem caseA (t : ℕ) (ht : Odd t) :
    ∃ P : ℕ, P.Prime ∧ SquareMultiplier (-1) (-(t : ℤ) ^ 2) P := by
  have ht0 : 0 < t := ht.pos
  haveI : NeZero (4 * t) := ⟨by omega⟩
  obtain ⟨p, hpgt, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q := 4 * t) (a := 1) isUnit_one (4 * t + 4)
  have hmod : 1 ≡ p [MOD 4 * t] := ((ZMod.natCast_eq_natCast_iff p 1 (4 * t)).1 (by simpa using hpmod)).symm
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hp1).1 hmod
  have hkz : (p : ℤ) - 1 = 4 * t * k := by
    have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hk] at h1
    push_cast at h1
    linarith
  have h4 : 1 ≡ p [MOD 4] := hmod.of_dvd (dvd_mul_right 4 t)
  have hp4 : p % 4 = 1 := by simpa [Nat.ModEq] using h4.symm
  have hpodd : Odd p := Nat.odd_iff.2 (by omega)
  obtain ⟨M, hM⟩ : ∃ M, multModulus (-1) p = M := ⟨_, rfl⟩
  have h2 : 2 * (M : ℤ) = (p : ℤ) + 1 := by
    have := mm_prime (-1) (Or.inr rfl) p hp (by omega) hpodd
    rw [hM] at this
    linarith
  have hMk : (M : ℤ) = 1 + 2 * t * k := by linarith
  have hct : IsCoprime (M : ℤ) (t : ℤ) := ⟨1, -2 * k, by rw [hMk]; ring⟩
  have hMpos : 0 < M := by omega
  have hMlt : M < p := by omega
  have hcp := cop_lt M p hp hMpos hMlt
  have hpb := not_dvd_b1 t p hp (by omega) ht0
  have hE := notE_mul (-(t : ℤ) ^ 2) p hp (by omega) hpb
  have hg : Int.gcd M (-(t : ℤ) ^ 2 * p) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.1 ((hct.pow_right.neg_right).mul_right hcp)
  have hpm : (p : ZMod M) = -1 := by
    have h5 : ((((p : ℤ) + 1 : ℤ)) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨2, by linarith⟩
    push_cast at h5
    linear_combination h5
  have hinv : (p : ZMod M)⁻¹ = -1 := ZMod.inv_eq_of_mul_eq_one M _ _ (by rw [hpm]; ring)
  have hsq : IsSquare (((-(t : ℤ) ^ 2 : ℤ) : ZMod M) * ((p : ZMod M))⁻¹) := by
    rw [hinv]
    exact ⟨t, by push_cast; ring⟩
  refine ⟨p, hp, sq_prime (-1) _ (Or.inr rfl) p hp ?_ hpb hE M hM hg hsq⟩
  show (p : ℤ) % 4 = (-1 + 2) % 4
  omega

end P246j


theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_a (s : ℤ) (hs : Odd s) : ∃ P : ℕ, P.Prime ∧ SquareMultiplier (-1) (-s ^ 2) P := by
  have h := P246j.caseA s.natAbs (Int.natAbs_odd.2 hs)
  rwa [Int.natAbs_sq] at h
