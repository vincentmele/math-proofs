/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_2_3_local_factors`, Prove2Me theorem 6f4210fc-a96c-56f6-a54a-1515a89dc0ad
  https://prove2.me/theorems/6f4210fc-a96c-56f6-a54a-1515a89dc0ad
Submission 27e4af36-587d-4fec-888c-ba1c342fbffc by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:06 UTC.
Statement by vincentmele, published 2026-12-26 20:11 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:06 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_2_3_local_factors`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245b_uv_basic

open L2MinusVanishing

namespace P245BLoc

private lemma sq_sub_one (n : ℕ) (hn : 1 ≤ n) : n ^ 2 - 1 = (n - 1) * (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : (m + 1) ^ 2 = m * (m + 1 + 1) + 1 := by ring
  simp only [Nat.add_sub_cancel]
  omega

private lemma two_pow_dvd_iff {m : ℕ} (hm : m ≠ 0) (k : ℕ) : 2 ^ k ∣ m ↔ k ≤ padicValNat 2 m :=
  padicValNat_dvd_iff_le hm

private lemma lt_iff (a A : ℕ) (hA : 0 < A) (h : a ∣ A) : a < A ↔ ¬ A ∣ a := by
  constructor
  · intro hlt hd
    have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h hA) hd
    omega
  · intro hnd
    rcases (Nat.le_of_dvd hA h).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ dvd_refl _) hnd

private lemma two_part_lt {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : padicValNat 2 x < padicValNat 2 y)
    {k : ℕ} (h : (2 : ℤ) ^ k ∣ (x : ℤ) - y) : 2 ^ k ∣ x ∧ 2 ^ k ∣ y := by
  have hk : k ≤ padicValNat 2 x := by
    by_contra hcon
    push Not at hcon
    have h1 : (2 : ℤ) ^ (padicValNat 2 x + 1) ∣ (x : ℤ) - y := (pow_dvd_pow 2 hcon).trans h
    have h2 : 2 ^ (padicValNat 2 x + 1) ∣ y := (two_pow_dvd_iff hy _).2 (by omega)
    have h3 : (2 : ℤ) ^ (padicValNat 2 x + 1) ∣ (y : ℤ) := by exact_mod_cast h2
    have h4 : (2 : ℤ) ^ (padicValNat 2 x + 1) ∣ (x : ℤ) := by
      have := dvd_add h1 h3
      simpa using this
    have h5 : 2 ^ (padicValNat 2 x + 1) ∣ x := by exact_mod_cast h4
    exact absurd ((two_pow_dvd_iff hx _).1 h5) (by omega)
  exact ⟨(two_pow_dvd_iff hx _).2 hk, (two_pow_dvd_iff hy _).2 (by omega)⟩

private lemma two_part {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hne : padicValNat 2 x ≠ padicValNat 2 y)
    {k : ℕ} (h : (2 : ℤ) ^ k ∣ (x : ℤ) - y) : 2 ^ k ∣ x ∧ 2 ^ k ∣ y := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact two_part_lt hx hy hlt h
  · have h' : (2 : ℤ) ^ k ∣ (y : ℤ) - x := by
      rw [← neg_sub]; exact (dvd_neg).2 h
    exact (two_part_lt hy hx hgt h').symm

private lemma odd_prime_pow {ℓ k n : ℕ} (hℓ : ℓ.Prime) (hn : 1 ≤ n) (h : ℓ ^ k ∣ n ^ 2 - 1) :
    ℓ ∣ n + 1 ∨ ℓ ^ k ∣ n - 1 := by
  by_cases hd : ℓ ∣ n + 1
  · exact Or.inl hd
  · right
    rw [sq_sub_one n hn] at h
    exact (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hd)).dvd_of_dvd_mul_right h

private lemma not_dvd_both {ℓ n : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ) (hn : 1 ≤ n) (h1 : ℓ ∣ n + 1) (h2 : ℓ ∣ n - 1) :
    False := by
  have h3 : ℓ ∣ (n + 1) - (n - 1) := Nat.dvd_sub h1 h2
  have h4 : (n + 1) - (n - 1) = 2 := by omega
  rw [h4] at h3
  have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 h3
  subst this
  exact absurd hodd (by decide)

private lemma pow_succ_dvd_sq (n : ℕ) (hn : 1 ≤ n) (hno : Odd n) :
    2 ^ (padicValNat 2 (n - 1) + 1) ∣ n ^ 2 - 1 := by
  rw [sq_sub_one n hn, pow_succ]
  refine mul_dvd_mul (pow_padicValNat_dvd (p := 2)) ?_
  obtain ⟨k, hk⟩ := hno
  exact ⟨k + 1, by omega⟩

private lemma odd_part (m : ℕ) (hm : m ≠ 0) : ∃ x, Odd x ∧ m = 2 ^ padicValNat 2 m * x := by
  obtain ⟨x, hx⟩ := pow_padicValNat_dvd (p := 2) (n := m)
  refine ⟨x, ?_, hx⟩
  by_contra h
  rw [Nat.not_odd_iff_even] at h
  obtain ⟨r, hr⟩ := h
  apply pow_succ_padicValNat_not_dvd (p := 2) hm
  generalize padicValNat 2 m = v at hx ⊢
  exact ⟨r, by rw [hx, hr]; ring⟩

private lemma dvd_p_sub_one {m n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (h1 : m ∣ n - 1) (h2 : (m : ℤ) ∣ (n : ℤ) - p) :
    m ∣ p - 1 := by
  have h3 : (m : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
    have h4 : ((p - 1 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) - ((n : ℤ) - p) := by
      push_cast [Nat.cast_sub hn, Nat.cast_sub hp]; ring
    rw [h4]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr h1) h2
  exact Int.natCast_dvd_natCast.mp h3

end P245BLoc

open P245BLoc in
theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_2_3_local_factors (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    (0 < uP n p ↔ sval n < padicValNat 2 (p - 1) ∨
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ Nat.gcd (n + 1) (p - 1)) ∧
    (0 < vP n p ↔ padicValNat 2 (p - 1) = sval n ∨
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ Nat.gcd (n + 1) (p + 1)) := by
  obtain ⟨hu2, hv2, -, -⟩ := p245b_uv_basic n p hn hp hpn
  obtain ⟨hno, hn1, -⟩ := hn
  have hpo : Odd p := hno.of_dvd_nat hpn
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hpo; omega
  have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hno; omega
  have hne : n - 1 ≠ 0 := by omega
  have hpe : p - 1 ≠ 0 := by omega
  have hs : sval n = padicValNat 2 (n - 1) := rfl
  have hnsq : 0 < n ^ 2 - 1 := by
    have : 1 < n ^ 2 := by nlinarith
    omega
  have hpsq : 0 < p ^ 2 - 1 := by
    have : 1 < p ^ 2 := by nlinarith
    omega
  have ha_n : aP n p ∣ n - 1 := Nat.gcd_dvd_left _ _
  have ha_p : aP n p ∣ p - 1 := Nat.gcd_dvd_right _ _
  have ha_n2 : aP n p ∣ n ^ 2 - 1 := ha_n.trans (Nat.sub_one_dvd_pow_sub_one n 2)
  have ha_p2 : aP n p ∣ p ^ 2 - 1 := ha_p.trans (Nat.sub_one_dvd_pow_sub_one p 2)
  have ha_d : aP n p ∣ ((n : ℤ) - p).natAbs := by
    have h1 : ((aP n p : ℕ) : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr ha_n
    have h2 : ((aP n p : ℕ) : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr ha_p
    have h3 := dvd_sub h1 h2
    have h4 : ((n - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) = (n : ℤ) - p := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ p)]; ring
    rw [h4] at h3
    exact Int.natCast_dvd.mp h3
  have hAdvd : aP n p ∣ AP n p := Nat.dvd_gcd ha_n2 ha_p
  have hGdvd : aP n p ∣ GP n p := Nat.dvd_gcd (Nat.dvd_gcd ha_n2 ha_p2) ha_d
  have hApos : 0 < AP n p := Nat.gcd_pos_of_pos_right _ (by omega)
  have hGpos : 0 < GP n p := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hnsq)
  have hu : 0 < uP n p ↔ ¬ AP n p ∣ aP n p := by
    rw [← lt_iff _ _ hApos hAdvd]; omega
  have hv : 0 < vP n p ↔ ¬ GP n p ∣ aP n p := by
    rw [← lt_iff _ _ hGpos hGdvd]; omega
  rw [hu, hv, hs]
  refine ⟨?_, ?_⟩
  · -- part (a)
    constructor
    · intro hnd
      by_contra hcon
      push Not at hcon
      obtain ⟨hse, hno'⟩ := hcon
      apply hnd
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro ℓ k hℓ hk
      have hk1 : ℓ ^ k ∣ n ^ 2 - 1 := hk.trans (Nat.gcd_dvd_left _ _)
      have hk2 : ℓ ^ k ∣ p - 1 := hk.trans (Nat.gcd_dvd_right _ _)
      refine Nat.dvd_gcd ?_ hk2
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · simp [hk0]
      by_cases hℓ2 : ℓ = 2
      · subst hℓ2
        exact (two_pow_dvd_iff hne k).2 (le_trans ((two_pow_dvd_iff hpe k).1 hk2) hse)
      · have hodd : Odd ℓ := hℓ.odd_of_ne_two hℓ2
        rcases odd_prime_pow hℓ (by omega) hk1 with h | h
        · exact absurd (Nat.dvd_gcd h ((dvd_pow_self ℓ hk0.ne').trans hk2)) (hno' ℓ hℓ hodd)
        · exact h
    · intro h hAdvd
      rcases h with hlt | ⟨ℓ, hℓ, hodd, hdvd⟩
      · have h1 : 2 ^ (padicValNat 2 (n - 1) + 1) ∣ AP n p :=
          Nat.dvd_gcd (pow_succ_dvd_sq n (by omega) hno)
            ((two_pow_dvd_iff hpe _).2 (by omega))
        exact pow_succ_padicValNat_not_dvd hne (((h1.trans hAdvd).trans (Nat.gcd_dvd_left _ _)))
      · have h1 : ℓ ∣ n + 1 := hdvd.trans (Nat.gcd_dvd_left _ _)
        have h2 : ℓ ∣ p - 1 := hdvd.trans (Nat.gcd_dvd_right _ _)
        have h3 : ℓ ∣ AP n p := by
          refine Nat.dvd_gcd ?_ h2
          rw [sq_sub_one n (by omega)]
          exact Dvd.dvd.mul_left h1 _
        exact not_dvd_both hℓ hodd (by omega) h1 ((h3.trans hAdvd).trans (Nat.gcd_dvd_left _ _))
  · -- part (b)
    constructor
    · intro hnd
      by_contra hcon
      push Not at hcon
      obtain ⟨hse, hno'⟩ := hcon
      apply hnd
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro ℓ k hℓ hk
      have hk1 : ℓ ^ k ∣ n ^ 2 - 1 := hk.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      have hk3 : ℓ ^ k ∣ ((n : ℤ) - p).natAbs := hk.trans (Nat.gcd_dvd_right _ _)
      have hk3' : ((ℓ ^ k : ℕ) : ℤ) ∣ (n : ℤ) - p := Int.natCast_dvd.mpr hk3
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · simp [hk0]
      by_cases hℓ2 : ℓ = 2
      · subst hℓ2
        have hh : (2 : ℤ) ^ k ∣ ((n - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) := by
          have h4 : ((n - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) = (n : ℤ) - p := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ p)]; ring
          rw [h4]; exact_mod_cast hk3'
        obtain ⟨h5, h6⟩ := two_part hne hpe (fun h => hse h.symm) hh
        exact Nat.dvd_gcd h5 h6
      · have hodd : Odd ℓ := hℓ.odd_of_ne_two hℓ2
        rcases odd_prime_pow hℓ (by omega) hk1 with h | h
        · exfalso
          have hl3 : (ℓ : ℤ) ∣ (n : ℤ) - p := (Int.natCast_dvd_natCast.mpr (dvd_pow_self ℓ hk0.ne')).trans hk3'
          have hl4 : (ℓ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := by
            have h4 : ((p + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - ((n : ℤ) - p) := by push_cast; ring
            rw [h4]
            exact dvd_sub (Int.natCast_dvd_natCast.mpr h) hl3
          exact hno' ℓ hℓ hodd (Nat.dvd_gcd h (Int.natCast_dvd_natCast.mp hl4))
        · exact Nat.dvd_gcd h (dvd_p_sub_one (by omega) (by omega) h hk3')
    · intro h hGdvd
      rcases h with heq | ⟨ℓ, hℓ, hodd, hdvd⟩
      · -- e = s
        have hd3 : 2 ^ (padicValNat 2 (n - 1) + 1) ∣ ((n : ℤ) - p).natAbs := by
          obtain ⟨x, hxo, hx⟩ := odd_part (n - 1) hne
          obtain ⟨y, hyo, hy⟩ := odd_part (p - 1) hpe
          rw [heq] at hy
          generalize padicValNat 2 (n - 1) = s at hx hy ⊢
          obtain ⟨a, ha⟩ := hxo
          obtain ⟨b, hb⟩ := hyo
          have hn' : (n : ℤ) = 2 ^ s * (2 * a + 1) + 1 := by
            have := congrArg (Nat.cast : ℕ → ℤ) hx
            push_cast [Nat.cast_sub (by omega : 1 ≤ n), ha] at this
            linarith
          have hp' : (p : ℤ) = 2 ^ s * (2 * b + 1) + 1 := by
            have := congrArg (Nat.cast : ℕ → ℤ) hy
            push_cast [Nat.cast_sub (by omega : 1 ≤ p), hb] at this
            linarith
          refine Int.natCast_dvd.mp ⟨(a : ℤ) - b, ?_⟩
          push_cast
          rw [hn', hp']; ring
        have hdiv : 2 ^ (padicValNat 2 (n - 1) + 1) ∣ GP n p := by
          refine Nat.dvd_gcd (Nat.dvd_gcd (pow_succ_dvd_sq n (by omega) hno) ?_) hd3
          rw [← heq]; exact pow_succ_dvd_sq p (by omega) hpo
        exact pow_succ_padicValNat_not_dvd hne ((hdiv.trans hGdvd).trans (Nat.gcd_dvd_left _ _))
      · have h1 : ℓ ∣ n + 1 := hdvd.trans (Nat.gcd_dvd_left _ _)
        have h2 : ℓ ∣ p + 1 := hdvd.trans (Nat.gcd_dvd_right _ _)
        have h3 : ℓ ∣ GP n p := by
          refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
          · rw [sq_sub_one n (by omega)]; exact Dvd.dvd.mul_left h1 _
          · rw [sq_sub_one p (by omega)]; exact Dvd.dvd.mul_left h2 _
          · refine Int.natCast_dvd.mp ?_
            have h4 : (n : ℤ) - p = ((n + 1 : ℕ) : ℤ) - ((p + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [h4]
            exact dvd_sub (Int.natCast_dvd_natCast.mpr h1) (Int.natCast_dvd_natCast.mpr h2)
        exact not_dvd_both hℓ hodd (by omega) h1 ((h3.trans hGdvd).trans (Nat.gcd_dvd_left _ _))
