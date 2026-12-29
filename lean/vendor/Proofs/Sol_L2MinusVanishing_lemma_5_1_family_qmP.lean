/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_5_1_family_qmP`, Prove2Me theorem 0bdd5080-f0e1-542b-86bb-0fdc7ae90bc7
  https://prove2.me/theorems/0bdd5080-f0e1-542b-86bb-0fdc7ae90bc7
Submission 4be2ea1b-48d5-478f-b951-908f0dc1d0a4 by vincentmele,
  submitted 2026-12-27 03:26 UTC, accepted 2026-12-27 03:28 UTC.
Statement by vincentmele, published 2026-12-27 02:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_5_1_family_qmP`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_2_2_expansion
import Theorems.Thm_L2MinusVanishing_lemma_2_3_local_factors
import Theorems.Thm_L2MinusVanishing_thm_2_4_criterion
import Theorems.Thm_L2MinusVanishing_p245j_ap_window

open L2MinusVanishing

namespace P245JFam

private lemma two_pow_dvd_iff {m : ℕ} (hm : m ≠ 0) (k : ℕ) : 2 ^ k ∣ m ↔ k ≤ padicValNat 2 m :=
  padicValNat_dvd_iff_le hm

private lemma pv_two {x : ℕ} (hx : x ≠ 0) (h : x % 8 = 4) : padicValNat 2 x = 2 := by
  have h1 := (two_pow_dvd_iff hx 2).1 (show 4 ∣ x by omega)
  have h2 : ¬ 3 ≤ padicValNat 2 x := fun h' => by
    have := (two_pow_dvd_iff hx 3).2 h'
    have h4 : 8 ∣ x := this
    omega
  omega

private lemma dvd_of_mod_eq {ℓ N r : ℕ} (hℓ : 0 < ℓ) (h : N % ℓ = r) : ℓ ∣ N - r := by
  refine ⟨N / ℓ, ?_⟩
  have := Nat.div_add_mod N ℓ
  omega

private lemma dvd_succ_of_mod {ℓ N : ℕ} (hℓ : 0 < ℓ) (h : N % ℓ = ℓ - 1) : ℓ ∣ N + 1 := by
  have h1 := Nat.div_add_mod N ℓ
  refine ⟨N / ℓ + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

private lemma mem_Qw {w : ℝ} {ℓ : ℕ} (h : ℓ ∈ Qw w) : ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) ≤ w := by
  unfold Qw primesIcc5 at h
  simp only [Finset.mem_filter, Finset.mem_Icc] at h
  exact ⟨h.2, h.1.1, (Nat.le_floor_iff' (by omega)).1 h.1.2 |>.trans' le_rfl⟩

private lemma mem_Qw_iff {w : ℝ} {ℓ : ℕ} : ℓ ∈ Qw w ↔ ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) ≤ w := by
  constructor
  · exact mem_Qw
  · rintro ⟨hp, h5, hw⟩
    unfold Qw primesIcc5
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h5, Nat.le_floor hw⟩, hp⟩

private lemma Pw_pos (w : ℝ) : 0 < Pw w := by
  unfold Pw
  apply Finset.prod_pos
  intro ℓ hℓ
  exact (mem_Qw hℓ).1.pos

/-- `M > 2w` for `w ≥ 10`. -/
private lemma Mw_gt {w : ℝ} (hw : 10 ≤ w) : 2 * w < (Mw w : ℝ) := by
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (⌊w / 2⌋₊) (by
    have : (5 : ℕ) ≤ ⌊w / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega)
  have h5n : (5 : ℕ) ≤ ⌊w / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hpw : (p : ℝ) ≤ w := by
    have : (p : ℝ) ≤ 2 * (⌊w / 2⌋₊ : ℝ) := by exact_mod_cast hp2
    have := Nat.floor_le (show 0 ≤ w / 2 by linarith)
    linarith
  have hpQ : p ∈ Qw w := mem_Qw_iff.2 ⟨hp, by omega, hpw⟩
  have hdvd : p ∣ Pw w := Finset.dvd_prod_of_mem _ hpQ
  have hle : p ≤ Pw w := Nat.le_of_dvd (Pw_pos w) hdvd
  have hlt : w / 2 - 1 < (p : ℝ) := by
    have := Nat.lt_floor_add_one (w / 2)
    have h2 : (⌊w / 2⌋₊ : ℝ) < p := by exact_mod_cast hnp
    linarith
  have hMge : (24 * p : ℝ) ≤ Mw w := by
    unfold Mw
    have : ((24 * p : ℕ) : ℝ) ≤ ((24 * Pw w : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 24 hle
    push_cast at this ⊢
    exact this
  linarith

private lemma qw_spec {w : ℝ} (hw10 : 10 ≤ w) (hex : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ 21 [ZMOD (40 : ℕ)] ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ 2 * w) :
    (qw w).Prime ∧ qw w % 40 = 21 ∧ w < (qw w : ℝ) ∧ qw w < Mw w := by
  obtain ⟨p, hp, hpm, hpw1, hpw2⟩ := hex
  have hp40 : p % 40 = 21 := by
    have := Int.natCast_modEq_iff.1 (show ((p : ℕ) : ℤ) ≡ ((21 : ℕ) : ℤ) [ZMOD ((40 : ℕ) : ℤ)] by exact_mod_cast hpm)
    simpa [Nat.ModEq] using this
  have hne : {p : ℕ | p.Prime ∧ p % 40 = 21 ∧ w < (p : ℝ)}.Nonempty := ⟨p, hp, hp40, hpw1⟩
  have hmem := Nat.sInf_mem hne
  have hle : qw w ≤ p := Nat.sInf_le ⟨hp, hp40, hpw1⟩
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, ?_⟩
  have h1 : (qw w : ℝ) ≤ p := by exact_mod_cast hle
  have h2 := Mw_gt hw10
  have : (qw w : ℝ) < Mw w := by linarith
  exact_mod_cast this

end P245JFam

open P245JFam in
theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_5_1_family_qmP :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w → 5 ≤ w → ∀ m P : ℕ, m ∈ genBy (PwSet w) → m % 4 = 1 → P.Prime →
      Mw w < P → InAw w (qw w * m * P) →
        (1 < qw w * m * P ∧ ¬ (qw w * m * P).Prime) ∧ (qw w * m * P) % 12 = 1 ∧
          L2minus (qw w * m * P) ≠ 0 := by
  obtain ⟨w₁, hw₁⟩ := p245j_ap_window 40 21 (by norm_num) (by
    rw [Int.isCoprime_iff_gcd_eq_one]; norm_num)
  refine ⟨max 10 w₁, ?_⟩
  intro w hw hw5 m P hm hm4 hP hMP ha
  have hw10 : 10 ≤ w := le_trans (le_max_left _ _) hw
  have hwa : w₁ ≤ w := le_trans (le_max_right _ _) hw
  obtain ⟨hqp, hq40, hqw, hqM⟩ := qw_spec hw10 (by exact_mod_cast hw₁ w hwa)
  set q := qw w with hqdef
  obtain ⟨hm0, hmP⟩ := hm
  obtain ⟨ha24, haℓ⟩ := ha
  have hq2 := hqp.two_le
  have hq4 : q % 4 = 1 := by omega
  have hMpos : 0 < Mw w := by unfold Mw; have := Pw_pos w; omega
  have hPq : q < P := lt_trans hqM hMP
  -- P mod 4
  have hP4 : P % 4 = 1 := by
    have e1 := Nat.mul_mod (q * m) P 4
    have e2 := Nat.mul_mod q m 4
    have e3 : (q * m * P) % 4 = 1 := by omega
    rw [e2, hq4, hm4] at e1
    simp only [mul_one, Nat.one_mod_eq_one.mpr (by norm_num : 4 ≠ 1) ] at e1
    have := Nat.mod_lt P (show 0 < 4 by norm_num)
    rw [e3] at e1
    simp at e1
    omega
  have hPmem : P ∈ PwSet w := by
    refine ⟨hP, ?_, by omega, Or.inl hP4⟩
    intro h
    have := Nat.le_of_dvd hMpos h
    omega
  have hm_ne : m ≠ 0 := by omega
  have hcomp : ¬ (q * m * P).Prime := by
    rw [mul_assoc]
    refine Nat.not_prime_mul (by omega) ?_
    have : 1 ≤ m := hm0
    have h2 := hP.two_le
    nlinarith
  have hN : IsOddComposite (q * m * P) := ⟨Nat.odd_iff.2 (by omega), by omega, hcomp⟩
  refine ⟨⟨by omega, hcomp⟩, by omega, ?_⟩
  set N := q * m * P with hNdef
  have hne : N - 1 ≠ 0 := by omega
  have hs : sval N = 2 := pv_two hne (by omega)
  have hl : ∀ ℓ ∈ Qw w, ℓ ∣ N + 1 := by
    intro ℓ hℓ
    obtain ⟨hp, h5, -⟩ := mem_Qw hℓ
    exact dvd_succ_of_mod (by omega) (haℓ ℓ hℓ)
  -- good primes
  obtain ⟨-, hb⟩ := lemma_2_2_expansion N hN
  have good : ∀ p : ℕ, p ∈ PwSet w → p ∣ N → 0 < uP N p + vP N p := by
    intro p hpP hpN
    obtain ⟨hpp, -, -, hcase⟩ := hpP
    have hloc := lemma_2_3_local_factors N p hN hpp hpN
    have hnn := hb p (Nat.mem_primeFactors.2 ⟨hpp, hpN, by omega⟩)
    have hp2 := hpp.two_le
    have hpe : p - 1 ≠ 0 := by omega
    rcases hcase with h4 | ⟨ℓ, hℓ, hmod⟩
    · have h2 : 2 ≤ padicValNat 2 (p - 1) := (two_pow_dvd_iff hpe 2).1 (show 4 ∣ p - 1 by omega)
      rcases lt_or_eq_of_le h2 with hlt | heq
      · have : 0 < uP N p := hloc.1.2 (Or.inl (by rw [hs]; exact hlt))
        omega
      · have : 0 < vP N p := hloc.2.2 (Or.inl (by rw [hs]; exact heq.symm))
        omega
    · obtain ⟨hℓp, hℓ5, -⟩ := mem_Qw hℓ
      have hodd : Odd ℓ := hℓp.odd_of_ne_two (by omega)
      have hd1 := hl ℓ hℓ
      rcases hmod with h1 | h1
      · have hd2 : ℓ ∣ p - 1 := dvd_of_mod_eq (by omega) h1
        have : 0 < uP N p := hloc.1.2 (Or.inr ⟨ℓ, hℓp, hodd, Nat.dvd_gcd hd1 hd2⟩)
        omega
      · have hd2 : ℓ ∣ p + 1 := dvd_succ_of_mod (by omega) h1
        have : 0 < vP N p := hloc.2.2 (Or.inr ⟨ℓ, hℓp, hodd, Nat.dvd_gcd hd1 hd2⟩)
        omega
  -- the free prime q
  have hqm : ¬ q ∣ m := by
    intro h
    have : q ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hqp, h, hm_ne⟩
    exact (hmP q this).2.2.1 rfl
  have hqP : ¬ q ∣ P := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hqp hP).1 h
    omega
  have hqmP : ¬ q ∣ m * P := fun h => by
    rcases (Nat.Prime.dvd_mul hqp).1 h with h | h
    · exact hqm h
    · exact hqP h
  have hqN : q ∣ N := ⟨m * P, by rw [hNdef, mul_assoc]⟩
  have hqO : q ∈ Opart N := by
    refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hqp, hqN, by omega⟩, ?_⟩
    have : N.factorization q = 1 := by
      rw [hNdef, mul_assoc, Nat.factorization_mul (by omega) (Nat.mul_ne_zero hm_ne hP.ne_zero),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqmP]
      simp [Nat.Prime.factorization_self hqp]
    rw [this]; exact odd_one
  have hlocq := lemma_2_3_local_factors N q hN hqp hqN
  have h5Q : 5 ∈ Qw w := mem_Qw_iff.2 ⟨by norm_num, le_rfl, hw5⟩
  have hvq : 0 < vP N q := hlocq.2.2 (Or.inl (by
    rw [hs]; exact pv_two (by omega) (by omega)))
  have huq : 0 < uP N q := hlocq.1.2 (Or.inr ⟨5, by norm_num, ⟨2, rfl⟩,
    Nat.dvd_gcd (hl 5 h5Q) (by omega)⟩)
  rw [thm_2_4_criterion N hN]
  refine ⟨fun p hp => ?_, Or.inl ⟨q, hqO, huq, hvq⟩⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpN := Nat.dvd_of_mem_primeFactors hp
  rw [hNdef] at hpN
  rcases (Nat.Prime.dvd_mul hpp).1 hpN with hpqm | hpP'
  · rcases (Nat.Prime.dvd_mul hpp).1 hpqm with hpq | hpm
    · have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).1 hpq
      subst this; omega
    · exact good p (hmP p (Nat.mem_primeFactors.2 ⟨hpp, hpm, hm_ne⟩)) (by rw [hNdef]; exact hpN)
  · have : p = P := (Nat.prime_dvd_prime_iff_eq hpp hP).1 hpP'
    subst this
    exact good p hPmem (by rw [hNdef]; exact hpN)
