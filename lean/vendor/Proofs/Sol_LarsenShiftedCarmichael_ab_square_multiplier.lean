/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.ab_square_multiplier`, Prove2Me theorem 8b796d0b-0c9a-5d4d-8a86-6e4e4d9699cc
  https://prove2.me/theorems/8b796d0b-0c9a-5d4d-8a86-6e4e4d9699cc
Submission c926c609-1fa0-4cce-8244-4d43aa749e58 by vincentmele,
  submitted 2026-12-31 02:57 UTC, accepted 2026-12-31 02:59 UTC.
Statement by vincentmele, published 2026-12-31 02:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_ab_square_multiplier`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_mult_plus
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_mult_minus

namespace P262AB1S
open LarsenShiftedCarmichael

/-- An integer prime to `Q` is a unit modulo `Q`. -/
private lemma unit_of_coprime (Q : ℕ) (x : ℤ) (h : IsCoprime x (Q : ℤ)) : IsUnit (x : ZMod Q) := by
  obtain ⟨u, w, huw⟩ := h
  refine isUnit_iff_exists_inv.2 ⟨(u : ZMod Q), ?_⟩
  have h1 : ((u * x + w * Q : ℤ) : ZMod Q) = 1 := by rw [huw]; simp
  push_cast at h1
  rw [ZMod.natCast_self, mul_zero, add_zero] at h1
  rw [mul_comm]; exact h1

/-- From `x⁻¹ y = 1` modulo `Q`, with `x` a unit, `y ≡ x (mod Q)`. -/
private lemma modEq_of_inv_mul (Q : ℕ) (x : ℤ) (y : ℕ) (hx : IsCoprime x (Q : ℤ))
    (h : (x : ZMod Q)⁻¹ * (y : ZMod Q) = 1) : (y : ℤ) ≡ x [ZMOD Q] := by
  have hu := unit_of_coprime Q x hx
  have e : (y : ZMod Q) = (x : ZMod Q) := by
    calc (y : ZMod Q) = ((x : ZMod Q) * (x : ZMod Q)⁻¹) * (y : ZMod Q) := by
          rw [ZMod.mul_inv_of_unit _ hu, one_mul]
      _ = (x : ZMod Q) * ((x : ZMod Q)⁻¹ * (y : ZMod Q)) := by ring
      _ = (x : ZMod Q) := by rw [h, mul_one]
  have e' : ((y : ℤ) : ZMod Q) = ((x : ℤ) : ZMod Q) := by rw [Int.cast_natCast]; exact e
  exact (ZMod.intCast_eq_intCast_iff _ _ _).1 e'

/-- From `y ≡ A (mod Q)`, with `A` a unit, `A⁻¹ y = 1` modulo `Q`. -/
private lemma inv_mul_of_modEq (Q : ℕ) (A : ℤ) (y : ℕ) (hA : IsCoprime A (Q : ℤ))
    (h : (y : ℤ) ≡ A [ZMOD Q]) : (A : ZMod Q)⁻¹ * (y : ZMod Q) = 1 := by
  have hPa : (y : ZMod Q) = (A : ZMod Q) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 h
    simpa using this
  rw [hPa]
  exact ZMod.inv_mul_of_unit _ (unit_of_coprime Q A hA)

/-- A prime `p > N` with `p ≡ n (mod 12 q)`, for `n` prime to `q` and `n ≡ ±1 (mod 12)` (Dirichlet). -/
private lemma lift (q : ℕ) (hq : 0 < q) (A : ℤ) (hA : Int.gcd A q = 1) (n : ℤ) (hn : n ≡ A [ZMOD q])
    (h12 : n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12]) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (p : ℤ) ≡ n [ZMOD (12 * q : ℕ)] ∧ Nat.Coprime p (12 * q) := by
  have hc1 : IsCoprime n (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, ← Int.gcd_emod, hn, Int.gcd_emod]; exact hA
  have hc2 : IsCoprime n (12 : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, ← Int.gcd_emod]
    rcases h12 with h | h
    · unfold Int.ModEq at h; rw [h]; norm_num
    · unfold Int.ModEq at h; rw [h]; norm_num
  have hc : IsCoprime n ((12 * q : ℕ) : ℤ) := by push_cast; exact hc2.mul_right hc1
  haveI : NeZero (12 * q) := ⟨by omega⟩
  have hu := unit_of_coprime (12 * q) n hc
  obtain ⟨p, hpN, hp, hpn⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu N
  have hpn' : ((p : ℤ) : ZMod (12 * q)) = ((n : ℤ) : ZMod (12 * q)) := by
    rw [Int.cast_natCast]; exact hpn
  refine ⟨p, hp, hpN, (ZMod.intCast_eq_intCast_iff _ _ _).1 hpn', ?_⟩
  rw [← ZMod.isUnit_iff_coprime, hpn]; exact hu

/-- The conclusion for `(a, b)` from the conclusion of a multiplier lemma for `(q b, A', g c₀)` with target sign
`σ`, where `b = σ s² c₀`. -/
private lemma finish (a b : ℤ) (q : ℕ) (A : ℤ) (hA : Int.gcd A q = 1) (g c₀ s : ℕ) (σ : ℤ)
    (hbσ : b = σ * ((s ^ 2 * c₀ : ℕ) : ℤ)) (A' : ℤ) (hA'A : A' ≡ A [ZMOD q])
    (hA' : IsCoprime A' ((q * b.natAbs : ℕ) : ℤ))
    (P : ℕ) (hPsq : Squarefree P) (hPodd : Odd P) (hPcard : 2 ≤ P.primeFactors.card)
    (hPpf : ∀ p ∈ P.primeFactors, (p : ℤ) ≡ a + 2 [ZMOD 4] ∧ ¬ p ∣ g * c₀)
    (hlodd : Odd (lambdaA a P / 2)) (hlq : Nat.Coprime (lambdaA a P / 2) (q * b.natAbs))
    (hlgP : Nat.Coprime (lambdaA a P / 2) (g * c₀ * P))
    (hAP : (A' : ZMod (q * b.natAbs))⁻¹ * (P : ZMod (q * b.natAbs)) = 1)
    (hsq : IsSquare (((σ * ((g * c₀ * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA a P / 2))) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, (p : ℤ) ≡ a + 2 [ZMOD 4] ∧ ¬ p ∣ g ∧ ¬ (p : ℤ) ∣ b) ∧
      Odd (lambdaA a P / 2) ∧ Nat.Coprime (lambdaA a P / 2) q ∧
      Nat.Coprime (lambdaA a P / 2) (g * P) ∧ Int.gcd b (lambdaA a P / 2) = 1 ∧
      (A : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧
      IsSquare (((b * ((g * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA a P / 2)) := by
  have hPQ : (P : ℤ) ≡ A' [ZMOD (q * b.natAbs : ℕ)] := modEq_of_inv_mul _ A' P hA' hAP
  have hPcop : Nat.Coprime P (q * b.natAbs) := by
    have h1 : IsCoprime (P : ℤ) ((q * b.natAbs : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one] at hA' ⊢
      rw [← Int.gcd_emod, hPQ, Int.gcd_emod]; exact hA'
    exact Nat.isCoprime_iff_coprime.1 h1
  refine ⟨P, hPsq, hPodd, hPcard, fun p hp => ?_, hlodd, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, hg⟩ := hPpf p hp
    refine ⟨h4, fun hd => hg (dvd_mul_of_dvd_left hd _), fun hd => ?_⟩
    have hpb : p ∣ b.natAbs := Int.natCast_dvd.1 hd
    have hpP : p ∣ P := Nat.dvd_of_mem_primeFactors hp
    have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpP hPcop)
      (dvd_mul_of_dvd_right hpb q)
    omega
  · exact Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hlq
  · exact Nat.Coprime.coprime_dvd_right (mul_dvd_mul_right (dvd_mul_right _ _) _) hlgP
  · have e : ((lambdaA a P : ℕ) : ℤ) / 2 = ((lambdaA a P / 2 : ℕ) : ℤ) := by omega
    rw [e]
    unfold Int.gcd
    rw [Int.natAbs_natCast]
    exact (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hlq).symm
  · have hAq : IsCoprime A (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 hA
    apply inv_mul_of_modEq q A P hAq
    have h1 : (P : ℤ) ≡ A' [ZMOD q] :=
      Int.ModEq.of_dvd (by push_cast; exact dvd_mul_right _ _) hPQ
    exact h1.trans hA'A
  · have e : b * ((g * P : ℕ) : ℤ) = (s : ℤ) ^ 2 * (σ * ((g * c₀ * P : ℕ) : ℤ)) := by
      rw [hbσ]; push_cast; ring
    rw [e, Int.cast_mul, Int.cast_pow]
    exact (IsSquare.sq _).mul hsq

end P262AB1S

open LarsenShiftedCarmichael P262AB1S in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_ab_square_multiplier (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) : ABSquareMultiplierProperty a b := by
  intro q hq A hA hstar g hg hgodd hgsq hgb
  obtain ⟨n, hnA, hn0⟩ := hstar
  have hn : n ≡ 1 [ZMOD 12] ∨ (a = 1 ∧ n ≡ 11 [ZMOD 12]) := hn0
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hbn : 0 < b.natAbs := Int.natAbs_pos.2 hb0
  obtain ⟨c₀, s, hcs, hc₀sq⟩ := Nat.sq_mul_squarefree b.natAbs
  have hc₀dvd : c₀ ∣ b.natAbs := ⟨s ^ 2, by rw [← hcs]; ring⟩
  have hc₀pos : 0 < c₀ := Nat.pos_of_dvd_of_pos hc₀dvd hbn
  have hbodd : Odd b.natAbs := Int.natAbs_odd.2 hb
  have hc₀odd : Odd c₀ := Odd.of_dvd_nat hbodd hc₀dvd
  have hgc : Nat.Coprime g c₀ := by
    have h1 : Nat.Coprime b.natAbs g := by
      have h := hgb
      unfold Int.gcd at h
      rw [Int.natAbs_natCast] at h
      exact h
    exact (Nat.Coprime.coprime_dvd_left hc₀dvd h1).symm
  have hg'sq : Squarefree (g * c₀) := (Nat.squarefree_mul hgc).2 ⟨hgsq, hc₀sq⟩
  have hg'odd : Odd (g * c₀) := hgodd.mul hc₀odd
  have hg'pos : 0 < g * c₀ := Nat.mul_pos hg hc₀pos
  set σ : ℤ := b.sign with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases lt_or_gt_of_ne hb0 with h | h
    · right; exact Int.sign_eq_neg_one_of_neg h
    · left; exact Int.sign_eq_one_of_pos h
  have hbσ : b = σ * ((s ^ 2 * c₀ : ℕ) : ℤ) := by rw [hcs, hσdef, Int.sign_mul_natAbs]
  have h12 : n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12] := by
    rcases hn with h | h
    · exact Or.inl h
    · exact Or.inr h.2
  obtain ⟨p', hp', hp'N, hp'n, hp'cop⟩ := lift q hq A hA n hnA h12 b.natAbs
  have hq' : 0 < q * b.natAbs := Nat.mul_pos hq hbn
  have hp'b : Nat.Coprime p' b.natAbs := by
    refine (Nat.Prime.coprime_iff_not_dvd hp').2 fun hd => ?_
    have := Nat.le_of_dvd hbn hd
    omega
  have hp'q : Nat.Coprime p' q := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hp'cop
  have hp'Q : Nat.Coprime p' (q * b.natAbs) := Nat.Coprime.mul_right hp'q hp'b
  have hA'cop : IsCoprime (p' : ℤ) ((q * b.natAbs : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hp'Q
  have hA'gcd : Int.gcd (p' : ℤ) ((q * b.natAbs : ℕ) : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.1 hA'cop
  have hp'12 : (p' : ℤ) ≡ n [ZMOD 12] :=
    Int.ModEq.of_dvd (by push_cast; exact dvd_mul_right _ _) hp'n
  have hA'A : (p' : ℤ) ≡ A [ZMOD q] :=
    (Int.ModEq.of_dvd (by push_cast; exact dvd_mul_left _ _) hp'n).trans hnA
  rcases ha with rfl | rfl
  · obtain ⟨P, hPsq, hPodd, hPcard, hPpf, hlodd, hlq, hlgP, hAP, hsq⟩ :=
      p246b_ab1_mult_plus (q * b.natAbs) hq' (p' : ℤ) (by exact_mod_cast hA'gcd)
        ⟨(p' : ℤ), Int.ModEq.refl _, by
          rcases h12 with h | h
          · exact Or.inl (hp'12.trans h)
          · exact Or.inr (hp'12.trans h)⟩
        (g * c₀) hg'pos hg'odd hg'sq σ hσ
    refine finish 1 b q A hA g c₀ s σ hbσ (p' : ℤ) hA'A hA'cop P hPsq hPodd hPcard
      (fun p hp => ⟨?_, (hPpf p hp).2⟩) hlodd hlq hlgP hAP hsq
    have h3 := (hPpf p hp).1
    show (p : ℤ) % 4 = (1 + 2) % 4
    omega
  · have hn1 : n ≡ 1 [ZMOD 12] := by
      rcases hn with h | h
      · exact h
      · exact absurd h.1 (by norm_num)
    obtain ⟨P, hPsq, hPodd, hPcard, hPpf, hlodd, hlq, hlgP, hAP, hsq⟩ :=
      p246b_ab1_mult_minus (q * b.natAbs) hq' (p' : ℤ) (by exact_mod_cast hA'gcd)
        ⟨(p' : ℤ), Int.ModEq.refl _, hp'12.trans hn1⟩
        (g * c₀) hg'pos hg'odd hg'sq σ hσ
    refine finish (-1) b q A hA g c₀ s σ hbσ (p' : ℤ) hA'A hA'cop P hPsq hPodd hPcard
      (fun p hp => ⟨?_, (hPpf p hp).2⟩) hlodd hlq hlgP hAP hsq
    have h3 := (hPpf p hp).1
    show (p : ℤ) % 4 = (-1 + 2) % 4
    omega
