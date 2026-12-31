/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246j_sqmult_d`, Prove2Me theorem 15b28d0e-9af4-51df-965a-1cde3afdc46e
  https://prove2.me/theorems/15b28d0e-9af4-51df-965a-1cde3afdc46e
Submission f3c88519-5728-4f1d-b858-65ff0d204fc3 by vincentmele,
  submitted 2026-12-30 18:24 UTC, accepted 2026-12-30 18:26 UTC.
Statement by vincentmele, published 2026-12-30 18:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_d`;
  18 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import Theorems.Thm_LarsenShiftedCarmichael_p246y_lastprime
import Theorems.Thm_LarsenShiftedCarmichael_p246y_sqmod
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

private theorem sq_composite (a b : ℤ) (P : ℕ) (hP0 : 0 < P) (hsf : Squarefree P) (hodd : Odd P)
    (hr : ∀ r ∈ P.primeFactors, ¬ (r : ℤ) ∣ b ∧ (r : ℤ) ≡ a + 2 [ZMOD 4])
    (M : ℕ) (hM : multModulus a P = M) (hg : Int.gcd M (b * P) = 1)
    (hsq : IsSquare ((b : ZMod M) * ((P : ZMod M))⁻¹)) (hE : ¬ InE (b * P)) :
    SquareMultiplier a b P := by
  subst hM
  exact ⟨hP0, hsf, hodd, hr, hg, hsq, hE⟩

private theorem crt2 (m n : ℕ) (h : Nat.Coprime m n) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD n] := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h
  refine ⟨x * (v * n) + y * (u * m), ?_, ?_⟩
  · apply (Int.modEq_iff_dvd).2
    exact ⟨u * (x - y), by linear_combination (-x) * huv⟩
  · apply (Int.modEq_iff_dvd).2
    exact ⟨v * (y - x), by linear_combination (-y) * huv⟩

private theorem crt_four (m₁ m₂ m₃ m₄ : ℕ) (h12 : Nat.Coprime m₁ m₂) (h123 : Nat.Coprime (m₁ * m₂) m₃)
    (h1234 : Nat.Coprime (m₁ * m₂ * m₃) m₄) (x₁ x₂ x₃ x₄ : ℤ) :
    ∃ z : ℤ, z ≡ x₁ [ZMOD m₁] ∧ z ≡ x₂ [ZMOD m₂] ∧ z ≡ x₃ [ZMOD m₃] ∧ z ≡ x₄ [ZMOD m₄] := by
  obtain ⟨z₁, h11, h12'⟩ := crt2 m₁ m₂ h12 x₁ x₂
  obtain ⟨z₂, h21, h22⟩ := crt2 (m₁ * m₂) m₃ h123 z₁ x₃
  obtain ⟨z₃, h31, h32⟩ := crt2 (m₁ * m₂ * m₃) m₄ h1234 z₂ x₄
  have d3 : (m₃ : ℤ) ∣ ((m₁ * m₂ * m₃ : ℕ) : ℤ) := ⟨m₁ * m₂, by push_cast; ring⟩
  have e1 : (m₁ : ℤ) ∣ ((m₁ * m₂ : ℕ) : ℤ) := ⟨m₂, by push_cast; ring⟩
  have e2 : (m₂ : ℤ) ∣ ((m₁ * m₂ : ℕ) : ℤ) := ⟨m₁, by push_cast; ring⟩
  have e3 : ((m₁ * m₂ : ℕ) : ℤ) ∣ ((m₁ * m₂ * m₃ : ℕ) : ℤ) := ⟨m₃, by push_cast; ring⟩
  have a2 : z₃ ≡ z₂ [ZMOD ((m₁ * m₂ : ℕ) : ℤ)] := h31.of_dvd e3
  have a1 : z₃ ≡ z₁ [ZMOD ((m₁ * m₂ : ℕ) : ℤ)] := a2.trans h21
  exact ⟨z₃, (a1.of_dvd e1).trans h11, (a1.of_dvd e2).trans h12', (h31.of_dvd d3).trans h22, h32⟩

private theorem reduce_mod (z : ℤ) (Wn : ℕ) (hW : 0 < Wn) :
    ∃ c : ℕ, c < Wn ∧ (c : ℤ) ≡ z [ZMOD Wn] := by
  have hW' : (0 : ℤ) < Wn := by exact_mod_cast hW
  have h1 := Int.emod_lt_of_pos z hW'
  have h2 := Int.emod_nonneg z hW'.ne'
  refine ⟨(z % (Wn : ℤ)).toNat, ?_, ?_⟩
  · omega
  · rw [Int.toNat_of_nonneg h2]
    exact Int.mod_modEq z Wn

private theorem crt_four_nat (m₁ m₂ m₃ m₄ Wn : ℕ) (hW : 0 < Wn) (d1 : m₁ ∣ Wn) (d2 : m₂ ∣ Wn)
    (d3 : m₃ ∣ Wn) (d4 : m₄ ∣ Wn)
    (h12 : Nat.Coprime m₁ m₂) (h123 : Nat.Coprime (m₁ * m₂) m₃)
    (h1234 : Nat.Coprime (m₁ * m₂ * m₃) m₄) (x₁ x₂ x₃ x₄ : ℤ) :
    ∃ c : ℕ, c < Wn ∧ (c : ℤ) ≡ x₁ [ZMOD m₁] ∧ (c : ℤ) ≡ x₂ [ZMOD m₂] ∧
      (c : ℤ) ≡ x₃ [ZMOD m₃] ∧ (c : ℤ) ≡ x₄ [ZMOD m₄] := by
  obtain ⟨z, hz1, hz2, hz3, hz4⟩ := crt_four m₁ m₂ m₃ m₄ h12 h123 h1234 x₁ x₂ x₃ x₄
  obtain ⟨c, hc, hcz⟩ := reduce_mod z Wn hW
  have hi : ∀ m : ℕ, m ∣ Wn → (c : ℤ) ≡ z [ZMOD m] :=
    fun m hm => hcz.of_dvd (Int.natCast_dvd_natCast.2 hm)
  exact ⟨c, hc, (hi _ d1).trans hz1, (hi _ d2).trans hz2, (hi _ d3).trans hz3, (hi _ d4).trans hz4⟩

private theorem cop_cong (c x : ℤ) (m : ℕ) (h : c ≡ x [ZMOD m]) (hx : IsCoprime x (m : ℤ)) :
    IsCoprime c (m : ℤ) := by
  obtain ⟨u, v, huv⟩ := hx
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.1 h.symm
  exact ⟨u, v - u * w, by linear_combination huv + u * hw⟩

private theorem odd_cop2 (m : ℕ) (hm : Odd m) : IsCoprime (2 : ℤ) (m : ℤ) := by
  obtain ⟨e, he⟩ := hm
  exact ⟨-(e : ℤ), 1, by rw [he]; push_cast; ring⟩

private theorem cop_prime (q : ℕ) (hq : q.Prime) (x : ℤ) (hx : (x : ZMod q) ≠ 0) :
    IsCoprime x (q : ℤ) := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have h : ¬ (q : ℤ) ∣ x := fun h => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).2 h)
  exact ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hq).irreducible).2 h).symm

private theorem caseD (t : ℕ) (ht : Odd t) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧
      SquareMultiplier 1 (-3 * (t : ℤ) ^ 2) (p₁ * p₂) := by
  have ht0 : 0 < t := ht.pos
  -- the first prime
  haveI : NeZero (12 * t) := ⟨by omega⟩
  obtain ⟨p₁, hp₁gt, hp₁, hp₁mod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q := 12 * t) (a := -1) isUnit_one.neg (12 * t + 12)
  have hd1 : ((12 * t : ℕ) : ℤ) ∣ (p₁ : ℤ) + 1 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    push_cast
    rw [hp₁mod]
    ring
  obtain ⟨k, hk⟩ := hd1
  push_cast at hk
  have h12 : (12 : ℤ) ∣ (p₁ : ℤ) + 1 := ⟨t * k, by rw [hk]; ring⟩
  have hp₁4 : p₁ % 4 = 3 := by omega
  have hp₁3 : p₁ % 3 = 2 := by omega
  have hp₁odd : Odd p₁ := Nat.odd_iff.2 (by omega)
  have hp₁5 : 5 ≤ p₁ := by omega
  obtain ⟨M₁, hM₁def⟩ : ∃ M₁ : ℕ, M₁ = (p₁ - 1) / 2 := ⟨_, rfl⟩
  have hM₁2 : 2 * (M₁ : ℤ) = (p₁ : ℤ) - 1 := by omega
  have hM₁k : (M₁ : ℤ) = 6 * t * k - 1 := by linarith
  have hM₁lt : M₁ < p₁ := by omega
  have hM₁pos : 0 < M₁ := by omega
  have hM₁odd : Odd M₁ := Nat.odd_iff.2 (by omega)
  have hM₁2c : IsCoprime (M₁ : ℤ) 2 := ⟨-1, 3 * t * k, by rw [hM₁k]; ring⟩
  have hM₁3 : IsCoprime (M₁ : ℤ) 3 := ⟨-1, 2 * t * k, by rw [hM₁k]; ring⟩
  have hM₁t : IsCoprime (M₁ : ℤ) (t : ℤ) := ⟨-1, 6 * k, by rw [hM₁k]; ring⟩
  have hM₁p₁ : IsCoprime (M₁ : ℤ) (p₁ : ℤ) := cop_lt M₁ p₁ hp₁ hM₁pos hM₁lt
  -- a nonsquare ν modulo p₁ with 2ν + 1 ≠ 0
  haveI : Fact p₁.Prime := ⟨hp₁⟩
  have h2p : (2 : ZMod p₁) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p₁) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (ZMod p₁) p₁ 2).1 h'
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3p : (3 : ZMod p₁) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod p₁) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (ZMod p₁) p₁ 3).1 h'
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨ν, hνns, hν⟩ : ∃ ν : ZMod p₁, ¬ IsSquare ν ∧ 2 * ν + 1 ≠ 0 := by
    obtain ⟨ν₁, hν₁⟩ := FiniteField.exists_nonsquare (F := ZMod p₁)
      (by rw [ZMod.ringChar_zmod_n]; omega)
    by_cases h : 2 * ν₁ + 1 = 0
    · refine ⟨4 * ν₁, ?_, ?_⟩
      · rintro ⟨w, hw⟩
        apply hν₁
        refine ⟨w * 2⁻¹, ?_⟩
        have h2inv : (2 : ZMod p₁) * 2⁻¹ = 1 := mul_inv_cancel₀ h2p
        calc ν₁ = ν₁ * (2 * 2⁻¹) ^ 2 := by rw [h2inv]; ring
          _ = (4 * ν₁) * (2⁻¹ * 2⁻¹) := by ring
          _ = (w * 2⁻¹) * (w * 2⁻¹) := by rw [hw]; ring
      · intro h'
        apply h3p
        linear_combination 4 * h - h'
    · exact ⟨ν₁, hν₁, h⟩
  have hν0 : ν ≠ 0 := by
    rintro rfl
    exact hνns ⟨0, by ring⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℕ, (c₁ : ZMod p₁) = 2 * ν + 1 := ⟨(2 * ν + 1).val, ZMod.natCast_zmod_val _⟩
  have hc₁a : IsCoprime (c₁ : ℤ) (p₁ : ℤ) := cop_prime p₁ hp₁ _ (by rw [Int.cast_natCast, hc₁]; exact hν)
  have hc₁b : IsCoprime ((c₁ : ℤ) - 1) (p₁ : ℤ) := cop_prime p₁ hp₁ _ (by
    push_cast
    rw [hc₁]
    intro h
    apply mul_ne_zero h2p hν0
    linear_combination h)
  -- the class c modulo W = 8 (3t) M₁ p₁
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ, W = 8 * (3 * t) * M₁ * p₁ := ⟨_, rfl⟩
  have hWpos : 0 < W := by
    rw [hWdef]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hM₁pos) hp₁.pos
  have h3t_odd : Odd (3 * t) := Odd.mul (by decide) ht
  have hcop1 : Nat.Coprime 8 (3 * t) := by
    have := Nat.Coprime.pow_left 3 (Nat.coprime_two_left.2 h3t_odd)
    simpa using this
  have hcop2 : Nat.Coprime (8 * (3 * t)) M₁ := by
    refine Nat.isCoprime_iff_coprime.1 ?_
    have h8 : IsCoprime (8 : ℤ) (M₁ : ℤ) := by
      have := hM₁2c.symm.pow_left (m := 3)
      norm_num at this
      exact this
    have h3t : IsCoprime ((3 : ℤ) * t) (M₁ : ℤ) := IsCoprime.mul_left hM₁3.symm hM₁t.symm
    push_cast
    exact IsCoprime.mul_left h8 h3t
  have hcop3 : Nat.Coprime (8 * (3 * t) * M₁) p₁ := by
    refine Nat.isCoprime_iff_coprime.1 ?_
    have h8 : IsCoprime (8 : ℤ) (p₁ : ℤ) := by
      have := (odd_cop2 p₁ hp₁odd).pow_left (m := 3)
      norm_num at this
      exact this
    have h3t : IsCoprime ((3 * t : ℕ) : ℤ) (p₁ : ℤ) := cop_lt (3 * t) p₁ hp₁ (by omega) (by omega)
    push_cast at h3t ⊢
    exact IsCoprime.mul_left (IsCoprime.mul_left h8 h3t) hM₁p₁
  obtain ⟨c, hcW, hc8, hc3t, hcM, hcp⟩ := crt_four_nat 8 (3 * t) M₁ p₁ W hWpos
    (by rw [hWdef]; exact ⟨3 * t * M₁ * p₁, by ring⟩)
    (by rw [hWdef]; exact ⟨8 * M₁ * p₁, by ring⟩)
    (by rw [hWdef]; exact ⟨8 * (3 * t) * p₁, by ring⟩)
    (by rw [hWdef]; exact ⟨8 * (3 * t) * M₁, by ring⟩)
    hcop1 hcop2 hcop3 3 (-1) (-3) (c₁ : ℤ)
  -- consequences of the congruences
  have hc8' : c % 8 = 3 := by
    have := hc8
    unfold Int.ModEq at this
    omega
  have h3c : (3 : ℤ) ∣ (c : ℤ) + 1 := by
    have h1 := Int.modEq_iff_dvd.1 hc3t.symm
    have h2 : ((3 * t : ℕ) : ℤ) ∣ (c : ℤ) + 1 := by simpa using h1
    exact dvd_trans ⟨t, by push_cast; ring⟩ h2
  have hc3 : (c : ℤ) % 3 = 2 := by omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (c - 1) / 2 := ⟨_, rfl⟩
  have hn2 : 2 * n + 1 = c := by omega
  have hn4 : n % 4 = 1 := by omega
  have hn3 : n % 3 = 2 := by omega
  -- coprimality of c to W and of n to W/2
  have hcopc : IsCoprime (c : ℤ) (W : ℤ) := by
    have e1 : IsCoprime (c : ℤ) ((8 : ℕ) : ℤ) :=
      cop_cong _ 3 8 hc8 ⟨3, -1, by norm_num⟩
    have e2 : IsCoprime (c : ℤ) ((3 * t : ℕ) : ℤ) :=
      cop_cong _ (-1) _ hc3t ⟨-1, 0, by ring⟩
    have e3 : IsCoprime (c : ℤ) (M₁ : ℤ) :=
      cop_cong _ (-3) _ hcM hM₁3.symm.neg_left
    have e4 : IsCoprime (c : ℤ) (p₁ : ℤ) := cop_cong _ _ _ hcp hc₁a
    rw [hWdef]
    push_cast at e1 e2 ⊢
    exact ((e1.mul_right e2).mul_right e3).mul_right e4
  have hcopn : IsCoprime (n : ℤ) ((4 * (3 * t) * M₁ * p₁ : ℕ) : ℤ) := by
    have f2 : IsCoprime ((c : ℤ) - 1) ((3 * t : ℕ) : ℤ) := by
      refine cop_cong _ (-1 - 1) _ (Int.ModEq.sub_right 1 hc3t) ?_
      have := (odd_cop2 (3 * t) h3t_odd).neg_left
      norm_num at this ⊢
      exact this
    have f3 : IsCoprime ((c : ℤ) - 1) (M₁ : ℤ) := by
      refine cop_cong _ (-3 - 1) _ (Int.ModEq.sub_right 1 hcM) ?_
      have := ((odd_cop2 M₁ hM₁odd).pow_left (m := 2)).neg_left
      norm_num at this ⊢
      exact this
    have f4 : IsCoprime ((c : ℤ) - 1) (p₁ : ℤ) :=
      cop_cong _ _ _ (Int.ModEq.sub_right 1 hcp) hc₁b
    have f5 : IsCoprime ((c : ℤ) - 1) ((3 * t : ℕ) * M₁ * p₁ : ℤ) := by
      push_cast at f2 ⊢
      exact (f2.mul_right f3).mul_right f4
    have f6 : IsCoprime (n : ℤ) ((3 * t : ℕ) * M₁ * p₁ : ℤ) := by
      refine IsCoprime.of_mul_left_right (x := 2) ?_
      have : (2 : ℤ) * n = (c : ℤ) - 1 := by omega
      rw [this]
      exact f5
    have hn_odd : Odd n := Nat.odd_iff.2 (by omega)
    have f7 : IsCoprime (n : ℤ) 4 := by
      have := (odd_cop2 n hn_odd).symm.pow_right (n := 2)
      norm_num at this
      exact this
    push_cast at f6 ⊢
    have e : (4 : ℤ) * (3 * (t : ℤ)) * M₁ * p₁ = 4 * (3 * t * M₁ * p₁) := by ring
    rw [e]
    exact f7.mul_right f6
  have hWhalf : W = 2 * (4 * (3 * t) * M₁ * p₁) := by rw [hWdef]; ring
  have hWdiv : W / 2 = 4 * (3 * t) * M₁ * p₁ := by
    rw [hWhalf]; exact Nat.mul_div_cancel_left _ (by norm_num)
  have hcc : Nat.Coprime ((c - 1) / 2) (W / 2) := by
    rw [← hn, hWdiv]
    exact Nat.isCoprime_iff_coprime.1 hcopn
  have hcW' : Nat.Coprime c W := Nat.isCoprime_iff_coprime.1 hcopc
  -- the parity condition
  have hj : jacobiSym (-3 * (p₁ : ℤ)) ((c - 1) / 2) = 1 := by
    rw [← hn]
    have hn_odd : Odd n := Nat.odd_iff.2 (by omega)
    have hnc : (n : ZMod p₁) = ν := by
      have h1 : ((c : ℤ) : ZMod p₁) = ((c₁ : ℤ) : ZMod p₁) := (ZMod.intCast_eq_intCast_iff _ _ _).2 hcp
      push_cast at h1
      rw [hc₁, ← hn2] at h1
      push_cast at h1
      have : (2 : ZMod p₁) * (n - ν) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h2p
      · exact sub_eq_zero.1 h
    have e : (-3 : ℤ) * p₁ = (-1) * 3 * p₁ := by ring
    rw [e, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hn_odd,
      ZMod.χ₄_nat_one_mod_four hn4]
    have r3 := jacobiSym.quadratic_reciprocity_one_mod_four hn4 (show Odd 3 by decide)
    have r3' : jacobiSym 3 n = -1 := by
      have h1 : jacobiSym (n : ℤ) 3 = -1 := by
        rw [jacobiSym.mod_left]
        have : (n : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
        rw [this]
        norm_num
      simpa [h1] using r3.symm
    have rp := jacobiSym.quadratic_reciprocity_one_mod_four hn4 hp₁odd
    have rp' : jacobiSym (p₁ : ℤ) n = -1 := by
      rw [← rp]
      exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.2 (by simpa [hnc] using hνns)
    rw [r3', rp']
    norm_num
  -- the second prime
  have hv : Squarefree (-3 * (p₁ : ℤ)) := by
    rw [← Int.squarefree_natAbs]
    have : (-3 * (p₁ : ℤ)).natAbs = 3 * p₁ := by omega
    rw [this]
    refine Nat.squarefree_mul_iff.2 ⟨?_, Nat.prime_three.squarefree, hp₁.squarefree⟩
    exact (Nat.coprime_primes Nat.prime_three hp₁).2 (by omega)
  have hv1 : (-3 * (p₁ : ℤ)) ≠ 1 := by omega
  have hWv : 8 * (-3 * (p₁ : ℤ)) ∣ (W : ℤ) := ⟨-(t * M₁), by rw [hWdef]; push_cast; ring⟩
  have hc4 : c % 4 = 3 := by omega
  obtain ⟨p₂, hp₂, hp₂N, hp₂c, hp₂l⟩ := p246y_lastprime (-3 * (p₁ : ℤ)) hv hv1 W hWpos hWv c hcW'
    hc4 hcc hj (W + 3)
  have hp₁W : p₁ ≤ W := by
    rw [hWdef]
    exact Nat.le_mul_of_pos_left p₁ (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hM₁pos)
  have hp₁p₂ : p₁ < p₂ := by omega
  refine ⟨p₁, p₂, hp₁, hp₂, hp₁p₂, ?_⟩
  -- facts about p₂
  have hp₂8 : p₂ % 8 = 3 := by
    have := hp₂c.of_dvd (show 8 ∣ W from by rw [hWdef]; exact ⟨3 * t * M₁ * p₁, by ring⟩)
    unfold Nat.ModEq at this
    omega
  have hp₂odd : Odd p₂ := Nat.odd_iff.2 (by omega)
  obtain ⟨M₂, hM₂def⟩ : ∃ M₂ : ℕ, M₂ = (p₂ - 1) / 2 := ⟨_, rfl⟩
  have hM₂2 : 2 * (M₂ : ℤ) = (p₂ : ℤ) - 1 := by omega
  have hM₂odd : Odd M₂ := Nat.odd_iff.2 (by omega)
  have hM₂lt : M₂ < p₂ := by omega
  have hM₂pos : 0 < M₂ := by omega
  have hdivW : (W : ℤ) ∣ (p₂ : ℤ) - c := Nat.modEq_iff_dvd.1 hp₂c.symm
  have hdivW' : ((4 * (3 * t) * M₁ * p₁ : ℕ) : ℤ) ∣ (M₂ : ℤ) - n := by
    have h1 : (2 : ℤ) * ((4 * (3 * t) * M₁ * p₁ : ℕ) : ℤ) ∣ 2 * ((M₂ : ℤ) - n) := by
      have e1 : (2 : ℤ) * ((4 * (3 * t) * M₁ * p₁ : ℕ) : ℤ) = (W : ℤ) := by
        rw [hWhalf]; push_cast; ring
      have e2 : (2 : ℤ) * ((M₂ : ℤ) - n) = (p₂ : ℤ) - c := by omega
      rw [e1, e2]
      exact hdivW
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 h1
  have hM₂W : IsCoprime (M₂ : ℤ) ((4 * (3 * t) * M₁ * p₁ : ℕ) : ℤ) :=
    cop_cong _ n _ (Int.modEq_iff_dvd.2 hdivW').symm hcopn
  have hM₂3 : IsCoprime (M₂ : ℤ) 3 :=
    hM₂W.of_isCoprime_of_dvd_right ⟨4 * t * M₁ * p₁, by push_cast; ring⟩
  have hM₂t : IsCoprime (M₂ : ℤ) (t : ℤ) :=
    hM₂W.of_isCoprime_of_dvd_right ⟨12 * M₁ * p₁, by push_cast; ring⟩
  have hM₂p₁ : IsCoprime (M₂ : ℤ) (p₁ : ℤ) :=
    hM₂W.of_isCoprime_of_dvd_right ⟨12 * t * M₁, by push_cast; ring⟩
  have hM₂p₂ : IsCoprime (M₂ : ℤ) (p₂ : ℤ) := cop_lt M₂ p₂ hp₂ hM₂pos hM₂lt
  have hM₁p₂ : IsCoprime (M₁ : ℤ) (p₂ : ℤ) := cop_lt M₁ p₂ hp₂ hM₁pos (by omega)
  -- the multiplier modulus of p₁ p₂
  have hMP : multModulus 1 (p₁ * p₂) = Nat.lcm M₁ M₂ := by
    have hne : p₁ * p₂ ≠ 1 := by
      intro h
      have := Nat.mul_le_mul hp₁.two_le hp₂.two_le
      rw [h] at this
      omega
    have e1 : (((p₁ : ℤ) - 1).natAbs) = p₁ - 1 := by omega
    have e2 : (((p₂ : ℤ) - 1).natAbs) = p₂ - 1 := by omega
    have hl : lambdaA 1 (p₁ * p₂) = Nat.lcm (p₁ - 1) (p₂ - 1) := by
      simp only [lambdaA, if_neg hne]
      rw [Nat.primeFactors_mul hp₁.ne_zero hp₂.ne_zero, hp₁.primeFactors, hp₂.primeFactors,
        ← Finset.insert_eq, Finset.lcm_insert, Finset.lcm_singleton]
      simp only [normalize_eq, e1, e2]
      rfl
    unfold multModulus
    rw [hl, show p₁ - 1 = 2 * M₁ by omega, show p₂ - 1 = 2 * M₂ by omega, Nat.lcm_mul_left]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M, multModulus 1 (p₁ * p₂) = M := ⟨_, rfl⟩
  have hMl : M = Nat.lcm M₁ M₂ := by rw [← hM]; exact hMP
  have hkey : ∀ x : ℤ, IsCoprime (M₁ : ℤ) x → IsCoprime (M₂ : ℤ) x → IsCoprime (M : ℤ) x := by
    intro x h1 h2
    have h3 : IsCoprime ((M₁ : ℤ) * M₂) x := IsCoprime.mul_left h1 h2
    refine h3.of_isCoprime_of_dvd_left ?_
    rw [hMl]
    exact_mod_cast Nat.lcm_dvd_mul M₁ M₂
  have hM3 := hkey 3 hM₁3 hM₂3
  have hMt := hkey t hM₁t hM₂t
  have hMp₁ := hkey p₁ hM₁p₁ hM₂p₁
  have hMp₂ := hkey p₂ hM₁p₂ hM₂p₂
  have hModd : Odd M := by
    rw [hMl]
    exact Odd.of_dvd_nat (hM₁odd.mul hM₂odd) (Nat.lcm_dvd_mul _ _)
  have hg : Int.gcd M (-3 * (t : ℤ) ^ 2 * ((p₁ * p₂ : ℕ) : ℤ)) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.1
    push_cast
    exact (hM3.neg_right.mul_right hMt.pow_right).mul_right (hMp₁.mul_right hMp₂)
  have hcopP : Nat.Coprime (p₁ * p₂) M := by
    refine Nat.isCoprime_iff_coprime.1 ?_
    push_cast
    exact (hMp₁.mul_right hMp₂).symm
  -- squareness
  have hsqM := p246y_sqmod M hModd (-3 * (t : ℤ) ^ 2 * ((p₁ * p₂ : ℕ) : ℤ)) (by
    intro ℓ hℓ hℓM
    rw [hMl] at hℓM
    rcases (Nat.Prime.dvd_mul hℓ).1 (hℓM.trans (Nat.lcm_dvd_mul M₁ M₂)) with h1 | h2
    · have hℓ3t : ¬ (ℓ : ℤ) ∣ 3 * t :=
        not_dvd_of_cop ℓ hℓ M₁ _ h1 (IsCoprime.mul_right hM₁3 hM₁t)
      have hp₁ℓ : (p₁ : ℤ) ≡ 1 [ZMOD ℓ] := by
        refine (Int.modEq_iff_dvd.2 ?_).symm
        have : (ℓ : ℤ) ∣ 2 * (M₁ : ℤ) := Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 h1) 2
        rw [hM₁2] at this
        exact this
      have hℓW : (ℓ : ℤ) ∣ (W : ℤ) :=
        dvd_trans (Int.natCast_dvd_natCast.2 h1) ⟨8 * (3 * t) * p₁, by rw [hWdef]; push_cast; ring⟩
      have a1 : (c : ℤ) ≡ p₂ [ZMOD ℓ] := Int.modEq_iff_dvd.2 (dvd_trans hℓW hdivW)
      have a2 : (c : ℤ) ≡ -3 [ZMOD ℓ] := hcM.of_dvd (Int.natCast_dvd_natCast.2 h1)
      have hp₂ℓ : (p₂ : ℤ) ≡ -3 [ZMOD ℓ] := a1.symm.trans a2
      have h := (Int.ModEq.refl (-3 * (t : ℤ) ^ 2)).mul (hp₁ℓ.mul hp₂ℓ)
      have e : (-3 * (t : ℤ) ^ 2 * (1 * -3)) = (3 * t) ^ 2 := by ring
      rw [e] at h
      have hu : (-3 * (t : ℤ) ^ 2 * ((p₁ * p₂ : ℕ) : ℤ)) ≡ (3 * t) ^ 2 [ZMOD ℓ] := by
        push_cast
        exact h
      exact jac_sq ℓ hℓ _ _ hℓ3t hu
    · have hℓt : ¬ (ℓ : ℤ) ∣ t := not_dvd_of_cop ℓ hℓ M₂ (t : ℤ) h2 hM₂t
      have hp₂ℓ : (p₂ : ℤ) ≡ 1 [ZMOD ℓ] := by
        refine (Int.modEq_iff_dvd.2 ?_).symm
        have : (ℓ : ℤ) ∣ 2 * (M₂ : ℤ) := Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 h2) 2
        rw [hM₂2] at this
        exact this
      have hj2 := hp₂l ℓ hℓ (by rw [← hM₂def]; exact h2)
      have h := (Int.ModEq.refl (-3 * (t : ℤ) ^ 2 * p₁)).mul hp₂ℓ
      have e1 : -3 * (t : ℤ) ^ 2 * ((p₁ * p₂ : ℕ) : ℤ) = (-3 * (t : ℤ) ^ 2 * p₁) * p₂ := by
        push_cast; ring
      have e2 : (-3 * (t : ℤ) ^ 2 * p₁) * 1 = (-3 * (p₁ : ℤ)) * (t : ℤ) ^ 2 := by ring
      have hu : (-3 * (t : ℤ) ^ 2 * ((p₁ * p₂ : ℕ) : ℤ)) ≡ (-3 * (p₁ : ℤ)) * (t : ℤ) ^ 2 [ZMOD ℓ] := by
        rw [e1, ← e2]
        exact h
      rw [jacobiSym.mod_left' hu, jacobiSym.mul_left, hj2,
        jac_sq ℓ hℓ ((t : ℤ) ^ 2) t hℓt (Int.ModEq.refl _)] <;> norm_num)
  have hsq := sq_of_mul M (p₁ * p₂) (-3 * (t : ℤ) ^ 2) hcopP hsqM
  -- the primes of P
  have hpr : ∀ p : ℕ, p.Prime → p % 4 = 3 → t < p → p ≠ 3 →
      ¬ (p : ℤ) ∣ -3 * (t : ℤ) ^ 2 ∧ (p : ℤ) ≡ 1 + 2 [ZMOD 4] := by
    intro p hp hp4 htp hp3
    refine ⟨not_dvd_b3 t p hp htp hp3 ht0, ?_⟩
    show (p : ℤ) % 4 = (1 + 2) % 4
    omega
  have hE : ¬ InE (-3 * (t : ℤ) ^ 2 * ((p₁ * p₂ : ℕ) : ℤ)) := by
    have e : -3 * (t : ℤ) ^ 2 * ((p₁ * p₂ : ℕ) : ℤ) = (-3 * (t : ℤ) ^ 2 * p₁) * p₂ := by
      push_cast; ring
    rw [e]
    refine notE_mul _ p₂ hp₂ (by omega) ?_
    intro h
    have hpz : Prime (p₂ : ℤ) := Nat.prime_iff_prime_int.1 hp₂
    rcases hpz.dvd_or_dvd h with h1 | h1
    · exact not_dvd_b3 t p₂ hp₂ (by omega) (by omega) ht0 h1
    · have : p₂ ∣ p₁ := Int.natCast_dvd_natCast.1 h1
      have := Nat.le_of_dvd hp₁.pos this
      omega
  refine sq_composite 1 _ (p₁ * p₂) (Nat.mul_pos hp₁.pos hp₂.pos) ?_ (hp₁odd.mul hp₂odd) ?_ M hM hg hsq hE
  · exact Nat.squarefree_mul_iff.2
      ⟨(Nat.coprime_primes hp₁ hp₂).2 hp₁p₂.ne, hp₁.squarefree, hp₂.squarefree⟩
  · intro r hr
    rw [Nat.primeFactors_mul hp₁.ne_zero hp₂.ne_zero, hp₁.primeFactors, hp₂.primeFactors] at hr
    rcases Finset.mem_union.1 hr with h | h
    · rw [Finset.mem_singleton] at h
      rw [h]
      exact hpr p₁ hp₁ hp₁4 (by omega) (by omega)
    · rw [Finset.mem_singleton] at h
      rw [h]
      exact hpr p₂ hp₂ (by omega) (by omega) (by omega)

end P246j

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_d (s : ℤ) (hs : Odd s) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ SquareMultiplier 1 (-3 * s ^ 2) (p₁ * p₂) := by
  have h := P246j.caseD s.natAbs (Int.natAbs_odd.2 hs)
  rwa [Int.natAbs_sq] at h
