/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246j_sqmult_c`, Prove2Me theorem d024d21b-34c3-589b-bccd-fbe69f4f5e0f
  https://prove2.me/theorems/d024d21b-34c3-589b-bccd-fbe69f4f5e0f
Submission 26cbe4cc-0a6d-4c32-a7ee-0235391e5724 by vincentmele,
  submitted 2026-12-30 18:28 UTC, accepted 2026-12-30 18:29 UTC.
Statement by vincentmele, published 2026-12-30 18:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:29 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_c`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import Theorems.Thm_LarsenShiftedCarmichael_p246y_sqmod
import Theorems.Thm_LarsenShiftedCarmichael_p246j_lastprime_minus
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

private theorem caseC (t : ℕ) (ht : Odd t) :
    ∃ P : ℕ, P.Prime ∧ SquareMultiplier (-1) (-3 * (t : ℤ) ^ 2) P := by
  have ht0 : 0 < t := ht.pos
  have hcc : Nat.Coprime ((1 + 1) / 2) (24 * t / 2) := by
    have : (1 + 1) / 2 = 1 := by norm_num
    rw [this]; exact Nat.coprime_one_left _
  obtain ⟨p, hp, hpN, hpc, hpl⟩ := p246j_lastprime_minus 3 Int.prime_three.squarefree (by norm_num)
    (24 * t) (by omega) ⟨t, by push_cast; ring⟩ 1 (Nat.coprime_one_left _) (by norm_num) hcc
    (by simp) (24 * t + 3)
  have hpc' : 1 ≡ p [MOD 24 * t] := hpc.symm
  obtain ⟨j, hjj⟩ := Nat.modEq_iff_dvd.1 hpc'
  push_cast at hjj
  have hpz : (p : ℤ) = 1 + 24 * t * j := by linarith
  have h8 : p % 8 = 1 := by
    have := hpc.of_dvd (show 8 ∣ 24 * t from ⟨3 * t, by ring⟩)
    unfold Nat.ModEq at this
    omega
  have hpodd : Odd p := Nat.odd_iff.2 (by omega)
  obtain ⟨M, hM⟩ : ∃ M, multModulus (-1) p = M := ⟨_, rfl⟩
  have h2 : 2 * (M : ℤ) = (p : ℤ) + 1 := by
    have := mm_prime (-1) (Or.inr rfl) p hp (by omega) hpodd
    rw [hM] at this
    linarith
  have hMk : (M : ℤ) = 1 + 12 * t * j := by linarith
  have hct : IsCoprime (M : ℤ) (t : ℤ) := ⟨1, -12 * j, by rw [hMk]; ring⟩
  have h3 : IsCoprime (M : ℤ) 3 := ⟨1, -4 * t * j, by rw [hMk]; ring⟩
  have hMpos : 0 < M := by omega
  have hMlt : M < p := by omega
  have hMeq : (p + 1) / 2 = M := by omega
  have hcp := cop_lt M p hp hMpos hMlt
  have hpb := not_dvd_b3 t p hp (by omega) (by omega) ht0
  have hE := notE_mul (-3 * (t : ℤ) ^ 2) p hp (by omega) hpb
  have hg : Int.gcd M (-3 * (t : ℤ) ^ 2 * p) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.1 ((h3.neg_right.mul_right hct.pow_right).mul_right hcp)
  have hModd : Odd M := Nat.odd_iff.2 (by omega)
  have hsqM := p246y_sqmod M hModd (-3 * (t : ℤ) ^ 2 * p) (by
    intro ℓ hℓ hℓM
    have hj1 := hpl ℓ hℓ (by rw [hMeq]; exact hℓM)
    have hnot := not_dvd_of_cop ℓ hℓ M (t : ℤ) hℓM hct
    have hp1 : (-1 : ℤ) ≡ p [ZMOD ℓ] := by
      refine (Int.modEq_iff_dvd.2 ?_)
      have : (ℓ : ℤ) ∣ 2 * (M : ℤ) := Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 hℓM) 2
      rw [h2] at this
      have e : (p : ℤ) - -1 = (p : ℤ) + 1 := by ring
      rw [e]
      exact this
    have hmod : (-3 * (t : ℤ) ^ 2 * p) ≡ 3 * (t : ℤ) ^ 2 [ZMOD ℓ] := by
      have := (hp1.symm).mul_left (-3 * (t : ℤ) ^ 2)
      refine this.trans ?_
      have e : -3 * (t : ℤ) ^ 2 * -1 = 3 * (t : ℤ) ^ 2 := by ring
      rw [e]
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, hj1,
      jac_sq ℓ hℓ ((t : ℤ) ^ 2) t hnot (Int.ModEq.refl _)] <;> norm_num)
  have hsq := sq_of_mul M p (-3 * (t : ℤ) ^ 2) (Nat.isCoprime_iff_coprime.1 hcp.symm) hsqM
  refine ⟨p, hp, sq_prime (-1) _ (Or.inr rfl) p hp ?_ hpb hE M hM hg hsq⟩
  show (p : ℤ) % 4 = (-1 + 2) % 4
  omega

end P246j


theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_c (s : ℤ) (hs : Odd s) : ∃ P : ℕ, P.Prime ∧ SquareMultiplier (-1) (-3 * s ^ 2) P := by
  have h := P246j.caseC s.natAbs (Int.natAbs_odd.2 hs)
  rwa [Int.natAbs_sq] at h
