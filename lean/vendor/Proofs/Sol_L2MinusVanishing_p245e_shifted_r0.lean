/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_shifted_r0`, Prove2Me theorem fedeedba-431f-5403-b1ad-33090a82f14c
  https://prove2.me/theorems/fedeedba-431f-5403-b1ad-33090a82f14c
Submission a0be7c6f-6e85-4116-8d04-3434f9490fe5 by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:08 UTC.
Statement by vincentmele, published 2026-12-27 01:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_shifted_r0`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_hr_eq_3_52_instance
import Theorems.Thm_L2MinusVanishing_p245e_li_facts

open L2MinusVanishing

namespace P245Er0

private lemma li_nonneg {y : ℝ} (hy : 2 ≤ y) : 0 ≤ li y := by
  unfold li
  apply intervalIntegral.integral_nonneg hy
  intro s hs
  have : 0 ≤ Real.log s := Real.log_nonneg (by linarith [hs.1])
  positivity

/-- trivial bound for primes in a progression -/
private lemma piAP_le_div {y : ℝ} (hy : 0 ≤ y) (q : ℕ) (hq : 0 < q) (a : ℤ) :
    (piAP y q a : ℝ) ≤ y / q + 1 := by
  unfold piAP
  set S := (Finset.Icc 1 ⌊y⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]
  have hinj : Set.InjOn (fun p : ℕ => p / q) (S : Set ℕ) := by
    intro p hp p' hp' h
    simp only [S, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hp hp'
    have h1 : (p : ℤ) ≡ (p' : ℤ) [ZMOD q] := hp.2.2.trans hp'.2.2.symm
    rw [Int.natCast_modEq_iff] at h1
    have := Nat.div_add_mod p q
    have := Nat.div_add_mod p' q
    simp only at h
    unfold Nat.ModEq at h1
    rw [h] at *
    nlinarith
  have hmaps : ∀ p ∈ S, p / q ∈ Finset.range (⌊y⌋₊ / q + 1) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_range]
    have := Nat.div_le_div_right (c := q) hp.1.2
    omega
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at hcard
  have h2 : ((⌊y⌋₊ / q : ℕ) : ℝ) ≤ y / q := by
    calc ((⌊y⌋₊ / q : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) / q := Nat.cast_div_le
      _ ≤ y / q := div_le_div_of_nonneg_right (Nat.floor_le hy) (by positivity)
  calc (S.card : ℝ) ≤ ((⌊y⌋₊ / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ y / q + 1 := by push_cast; linarith

private lemma totient_sqfree (d : ℕ) (hd : Squarefree d) :
    (Nat.totient d : ℝ) = ∏ ℓ ∈ d.primeFactors, ((ℓ : ℝ) - 1) := by
  have hd0 : 0 < d := hd.ne_zero.bot_lt
  have h := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  have : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) :=
    Nat.eq_of_mul_eq_mul_left hd0 (by rw [mul_comm, h] : d * Nat.totient d = d * ∏ p ∈ d.primeFactors, (p - 1))
  rw [this]
  push_cast
  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hℓ).one_le]
  simp


private lemma li_mono {y t : ℝ} (hy : 2 ≤ y) (hyt : y ≤ t) : li y ≤ li t := by
  unfold li
  have hc : ∀ a b : ℝ, 2 ≤ a → 2 ≤ b → IntervalIntegrable (fun s : ℝ => 1 / Real.log s) MeasureTheory.volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_)
    · intro s hs
      rw [Set.uIcc_eq_union] at hs
      have : 2 ≤ s := by
        rcases hs with hs | hs
        · exact ha.trans hs.1
        · exact hb.trans hs.1
      exact (Real.log_pos (by linarith)).ne'
    · intro s hs
      rw [Set.uIcc_eq_union] at hs
      have : 2 ≤ s := by
        rcases hs with hs | hs
        · exact ha.trans hs.1
        · exact hb.trans hs.1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
  have h1 := intervalIntegral.integral_interval_sub_left (hc 2 t (le_refl _) (by linarith)) (hc 2 y le_rfl hy)
  have h2 : 0 ≤ ∫ s in y..t, 1 / Real.log s := by
    apply intervalIntegral.integral_nonneg hyt
    intro s hs
    have : 0 ≤ Real.log s := Real.log_nonneg (by linarith [hs.1])
    positivity
  linarith

private lemma Ebv_le' (t : ℝ) (ht : 2 ≤ t) (q : ℕ) (hq : 0 < q) :
    Ebv t q ≤ t / q + 1 + li t / (Nat.totient q : ℝ) := by
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hlit := li_nonneg ht
  have hR : 0 ≤ t / q + 1 + li t / (Nat.totient q : ℝ) := by positivity
  unfold Ebv
  apply Real.sSup_le _ hR
  rintro _ ⟨⟨y, l⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
  simp only
  have hli0 := li_nonneg h1
  have hp0 : (0 : ℝ) ≤ piAP y q l := Nat.cast_nonneg _
  have hp := piAP_le_div (by linarith : 0 ≤ y) q hq l
  have e1 : y / q ≤ t / q := div_le_div_of_nonneg_right h2 hqpos.le
  have e2 : li y / (Nat.totient q : ℝ) ≤ li t / (Nat.totient q : ℝ) :=
    div_le_div_of_nonneg_right (li_mono h1 h2) (by linarith)
  have e4 : 0 ≤ li y / (Nat.totient q : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

private lemma coprime6 (d : ℕ) (hsq : Squarefree d) (hd : SupportedOn {p : ℕ | 5 ≤ p} d) : Nat.Coprime d 6 := by
  by_contra h
  have hg : Nat.gcd d 6 ≠ 1 := h
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg
  have h1 : q ∣ d := hqd.trans (Nat.gcd_dvd_left _ _)
  have h2 : q ∣ 6 := hqd.trans (Nat.gcd_dvd_right _ _)
  have h5 : 5 ≤ q := hd q (Nat.mem_primeFactors.2 ⟨hq, h1, hsq.ne_zero⟩)
  have := Nat.le_of_dvd (by norm_num) h2
  interval_cases q <;> first | omega | exact absurd hq (by norm_num)

end P245Er0

open P245Er0 in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_shifted_r0 : ∃ t₂ : ℝ, 2 ≤ t₂ ∧ ∀ t : ℝ, t₂ ≤ t →
    CondR0 (shiftedSeq t) {p : ℕ | 5 ≤ p} omegaShifted (li t / 2) 3 (5 / 2) := by
  obtain ⟨t₂, ht₂, hf⟩ := L2MinusVanishing.p245e_li_facts
  refine ⟨t₂, ht₂, ?_⟩
  intro t ht
  obtain ⟨hX1, hXt, hXlog, h8, h4⟩ := hf t ht
  have ht2 : 2 ≤ t := le_trans ht₂ ht
  intro d hd hsup
  have hd0 : 0 < d := hd.ne_zero.bot_lt
  have hd6 := coprime6 d hd hsup
  have hodd : Odd d := Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hd6)
  have hcop4 : Nat.Coprime 4 d := by
    have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hodd)
    simpa using this
  set X := li t / 2 with hX
  have hlogX : 1 ≤ Real.log X := hX1
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hXpos : 0 < X := by
    by_contra h
    push_neg at h
    have : X * Real.log t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hlt.le
    linarith
  set ν := d.primeFactors.card with hν
  have hR := hr_eq_3_52_instance t ht2 d hd hd6
  have hE := Ebv_le' t ht2 (4 * d) (by omega)
  have hφ4 : (Nat.totient (4 * d) : ℝ) = 2 * (Nat.totient d : ℝ) := by
    rw [Nat.totient_mul hcop4]
    have : Nat.totient 4 = 2 := by decide
    rw [this]; push_cast; rfl
  have hφd : (4 / 5 : ℝ) ^ ν * d ≤ (Nat.totient d : ℝ) := by
    rw [totient_sqfree d hd]
    have hdR : (d : ℝ) = ∏ ℓ ∈ d.primeFactors, (ℓ : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
      push_cast; rfl
    rw [hdR, hν]
    have e : (4 / 5 : ℝ) ^ d.primeFactors.card = ∏ _ℓ ∈ d.primeFactors, (4 / 5 : ℝ) := by rw [Finset.prod_const]
    rw [e, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hp
      have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hsup p hp
      nlinarith
  have hφpos : 0 < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd0
  have hdR0 : (0 : ℝ) < d := by exact_mod_cast hd0
  set r : ℝ := (5 / 4 : ℝ) ^ ν with hr
  have hr1 : 1 ≤ r := one_le_pow₀ (by norm_num)
  have h45 : (4 / 5 : ℝ) ^ ν * (5 / 4 : ℝ) ^ ν = 1 := by rw [← mul_pow]; norm_num
  have hXφ : X / (Nat.totient d : ℝ) ≤ r * (X / d) := by
    rw [div_le_iff₀ hφpos]
    have : r * (X / d) * (4 / 5 : ℝ) ^ ν * d = X * ((4 / 5 : ℝ) ^ ν * r) := by
      field_simp
    calc X = r * (X / d) * ((4 / 5 : ℝ) ^ ν * d) := by
          have : r * (X / d) * ((4 / 5 : ℝ) ^ ν * d) = X * ((4 / 5 : ℝ) ^ ν * r) := by field_simp
          rw [this, hr, h45, mul_one]
      _ ≤ r * (X / d) * (Nat.totient d : ℝ) :=
          mul_le_mul_of_nonneg_left hφd (by positivity)
  have hli : li t / ((Nat.totient (4 * d) : ℕ) : ℝ) = X / (Nat.totient d : ℝ) := by
    rw [hφ4, hX]; field_simp
  have htd : t / ((4 * d : ℕ) : ℝ) ≤ 2 * (X * Real.log X / d) := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have : 2 * (X * Real.log X / d) * (4 * d) = 8 * (X * Real.log X) := by field_simp; ring
    rw [this]; exact h8
  have hXa : X / d ≤ X * Real.log X / d := by
    apply div_le_div_of_nonneg_right _ hdR0.le
    nlinarith
  set a := X * Real.log X / d with ha
  have ha0 : 0 ≤ a := by positivity
  have h2ν : (0 : ℝ) < 2 ^ ν := by positivity
  have hmain : |sieveRem (shiftedSeq t) omegaShifted X d| ≤ 2 ^ ν * (2 * a + 2 + r * a) := by
    refine hR.trans ?_
    apply mul_le_mul_of_nonneg_left _ h2ν.le
    rw [hli] at hE
    have hra : r * (X / d) ≤ r * a := mul_le_mul_of_nonneg_left hXa (by linarith)
    linarith [hE, htd, hXφ, hra]
  calc |sieveRem (shiftedSeq t) omegaShifted X d| ≤ 2 ^ ν * (2 * a + 2 + r * a) := hmain
    _ ≤ 3 * (a + 1) * (5 / 2 : ℝ) ^ ν := by
        have : (5 / 2 : ℝ) ^ ν = 2 ^ ν * r := by rw [hr, ← mul_pow]; norm_num
        rw [this]
        have : 2 * a + 2 + r * a ≤ 3 * r * (a + 1) := by nlinarith
        nlinarith
    _ = 3 * (X * Real.log X / d + 1) * (5 / 2) ^ ν := rfl
