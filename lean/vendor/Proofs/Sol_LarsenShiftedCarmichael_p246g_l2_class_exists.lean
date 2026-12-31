/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246g_l2_class_exists`, Prove2Me theorem 84011384-6c4f-5f22-852c-4b55b4e9b014
  https://prove2.me/theorems/84011384-6c4f-5f22-852c-4b55b4e9b014
Submission 2e5d272b-864c-42f6-bd25-f4753a11e6ad by vincentmele,
  submitted 2026-12-29 17:52 UTC, accepted 2026-12-29 17:53 UTC.
Statement by vincentmele, published 2026-12-29 17:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:53 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_class_exists`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib


namespace L2Aux

end L2Aux

open L2Aux Filter

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_class_exists (d r e : ℕ) (b : ℤ) (hd : 0 < d) (hr : 0 < r) (he : 0 < e)
    (hre : Nat.Coprime r e) (hcop : Int.gcd (b * d + 1) r = 1) :
    ∃ c : ℕ, c < d * r * e ∧ Nat.Coprime c (d * r * e) ∧ ∀ p : ℕ,
      ((p : ℤ) ≡ c [ZMOD ((d * r * e : ℕ) : ℤ)] ↔
        ((p : ℤ) ≡ b * d + 1 [ZMOD ((d * r : ℕ) : ℤ)] ∧ (p : ℤ) ≡ 1 [ZMOD ((d * e : ℕ) : ℤ)])) := by
  have hdr : 0 < d * r := Nat.mul_pos hd hr
  have hde : 0 < d * e := Nat.mul_pos hd he
  have hdre : 0 < d * r * e := Nat.mul_pos hdr he
  have hmodpos : (0 : ℤ) < ((d * r : ℕ) : ℤ) := by exact_mod_cast hdr
  -- natural representative of b*d+1 modulo d*r
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℕ, (a₀ : ℤ) = (b * d + 1) % ((d * r : ℕ) : ℤ) :=
    ⟨((b * d + 1) % ((d * r : ℕ) : ℤ)).toNat,
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmodpos.ne')⟩
  have ha₀mod : (a₀ : ℤ) ≡ b * d + 1 [ZMOD ((d * r : ℕ) : ℤ)] := by
    rw [ha₀]; exact Int.mod_modEq _ _
  -- compatibility
  have hgcd : Nat.gcd (d * r) (d * e) = d := by
    rw [Nat.gcd_mul_left, hre, mul_one]
  have hcompat : a₀ ≡ 1 [MOD Nat.gcd (d * r) (d * e)] := by
    rw [hgcd]
    have h1 : (a₀ : ℤ) ≡ b * d + 1 [ZMOD (d : ℤ)] :=
      Int.ModEq.of_dvd (show ((d : ℤ)) ∣ ((d * r : ℕ) : ℤ) by push_cast; exact dvd_mul_right _ _) ha₀mod
    have h2 : b * d + 1 ≡ 1 [ZMOD (d : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-b, by ring⟩
    exact Int.natCast_modEq_iff.mp (by simpa using h1.trans h2)
  set s := Nat.chineseRemainder' hcompat with hs
  have hk1 : (s : ℕ) ≡ a₀ [MOD d * r] := s.2.1
  have hk2 : (s : ℕ) ≡ 1 [MOD d * e] := s.2.2
  have hlcm : Nat.lcm (d * r) (d * e) = d * r * e := by
    rw [Nat.lcm_mul_left, Nat.Coprime.lcm_eq_mul hre, mul_assoc]
  have hklt : (s : ℕ) < d * r * e := by
    have := Nat.chineseRemainder'_lt_lcm hcompat hdr.ne' hde.ne'
    rwa [hlcm] at this
  have hk1z : ((s : ℕ) : ℤ) ≡ b * d + 1 [ZMOD ((d * r : ℕ) : ℤ)] :=
    (Int.natCast_modEq_iff.mpr hk1).trans ha₀mod
  have hk2z : ((s : ℕ) : ℤ) ≡ 1 [ZMOD ((d * e : ℕ) : ℤ)] := by
    simpa using Int.natCast_modEq_iff.mpr hk2
  refine ⟨s, hklt, ?_, ?_⟩
  · -- coprimality
    have hcopde : Nat.Coprime (s : ℕ) (d * e) := by
      have := hk2.gcd_eq
      rw [Nat.gcd_one_left] at this
      exact this
    have hcopdr : Nat.Coprime (s : ℕ) (d * r) := by
      have h1 : IsCoprime (b * d + 1) (d : ℤ) := ⟨1, -b, by ring⟩
      have h2 : IsCoprime (b * d + 1) (r : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
      have h3 : IsCoprime (b * d + 1) ((d * r : ℕ) : ℤ) := by
        push_cast; exact h1.mul_right h2
      have h4 : IsCoprime (a₀ : ℤ) ((d * r : ℕ) : ℤ) := by
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ha₀mod
        have : b * d + 1 = (a₀ : ℤ) + ((d * r : ℕ) : ℤ) * t := by linarith
        rw [this] at h3
        exact IsCoprime.add_mul_left_left_iff.mp h3
      have h5 : Nat.Coprime a₀ (d * r) := Nat.isCoprime_iff_coprime.mp h4
      have this := hk1.gcd_eq
      exact this.trans h5
    have : Nat.Coprime (s : ℕ) ((d * r) * (d * e)) := Nat.Coprime.mul_right hcopdr hcopde
    exact Nat.Coprime.coprime_dvd_right ⟨d, by ring⟩ this
  · intro p
    have e1 : (p : ℤ) ≡ (s : ℕ) [ZMOD ((d * r * e : ℕ) : ℤ)] ↔
        (p : ℤ) ≡ (s : ℕ) [ZMOD ((d * r : ℕ) : ℤ)] ∧ (p : ℤ) ≡ (s : ℕ) [ZMOD ((d * e : ℕ) : ℤ)] := by
      rw [Int.modEq_and_modEq_iff_modEq_lcm]
      have : (((d * r : ℕ) : ℤ).lcm ((d * e : ℕ) : ℤ)) = d * r * e := by
        rw [Int.lcm_natCast_natCast, hlcm]
      rw [this]
    rw [e1]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hk1z, h2.trans hk2z⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hk1z.symm, h2.trans hk2z.symm⟩
