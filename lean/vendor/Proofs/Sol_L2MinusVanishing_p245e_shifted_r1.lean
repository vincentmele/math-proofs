/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_shifted_r1`, Prove2Me theorem b9985110-3f3d-577e-bf81-a76648c6719f
  https://prove2.me/theorems/b9985110-3f3d-577e-bf81-a76648c6719f
Submission f88f773a-3689-46ea-a758-d97a5f1efa83 by vincentmele,
  submitted 2026-12-27 02:12 UTC, accepted 2026-12-27 02:15 UTC.
Statement by vincentmele, published 2026-12-27 01:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_shifted_r1`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_hr_eq_3_52_instance
import Theorems.Thm_L2MinusVanishing_lemma_4_3_bombieri_instance
import Theorems.Thm_L2MinusVanishing_p245e_li_facts
import Theorems.Thm_L2MinusVanishing_p245e_shifted_r0

open L2MinusVanishing

namespace P245Er1

private lemma coprime6 (d : ℕ) (hsq : Squarefree d) (hd : SupportedOn {p : ℕ | 5 ≤ p} d) : Nat.Coprime d 6 := by
  by_contra h
  have hg : Nat.gcd d 6 ≠ 1 := h
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg
  have h1 : q ∣ d := hqd.trans (Nat.gcd_dvd_left _ _)
  have h2 : q ∣ 6 := hqd.trans (Nat.gcd_dvd_right _ _)
  have h5 : 5 ≤ q := hd q (Nat.mem_primeFactors.2 ⟨hq, h1, hsq.ne_zero⟩)
  have := Nat.le_of_dvd (by norm_num) h2
  interval_cases q <;> first | omega | exact absurd hq (by norm_num)


private lemma Ebv_nonneg (x : ℝ) (q : ℕ) : 0 ≤ Ebv x q := by
  unfold Ebv
  apply Real.sSup_nonneg
  rintro _ ⟨_, _, rfl⟩
  exact abs_nonneg _


private lemma pow_le_of_supported (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 5) (d : ℕ) (hsq : Squarefree d)
    (hd : SupportedOn {p : ℕ | 5 ≤ p} d) : c ^ d.primeFactors.card ≤ (d : ℝ) := by
  have e : c ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, c := by rw [Finset.prod_const]
  have hdR : (d : ℝ) = ∏ ℓ ∈ d.primeFactors, (ℓ : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    push_cast; rfl
  rw [e, hdR]
  apply Finset.prod_le_prod (fun _ _ => hc0)
  intro p hp
  have : (5 : ℝ) ≤ p := by exact_mod_cast hd p hp
  linarith

private lemma log_rpow_le {X : ℝ} (hX : 1 ≤ X) {s e : ℝ} (hs : 0 < s) (he : 0 < e) :
    Real.log X ^ s ≤ X ^ (e * s) / e ^ s := by
  have h := Real.log_le_rpow_div (by linarith : 0 ≤ X) he
  have h0 : 0 ≤ Real.log X := Real.log_nonneg hX
  calc Real.log X ^ s ≤ (X ^ e / e) ^ s := Real.rpow_le_rpow h0 h hs.le
    _ = X ^ (e * s) / e ^ s := by
        rw [Real.div_rpow (Real.rpow_nonneg (by linarith) _) he.le, ← Real.rpow_mul (by linarith)]

open Classical in
private lemma sum_small (t X : ℝ) (hX1 : 1 ≤ X)
    (hR0 : CondR0 (shiftedSeq t) {p : ℕ | 5 ≤ p} omegaShifted X 3 (5 / 2)) (D : ℝ) (hD : 0 ≤ D) :
    ∑ d ∈ (Finset.range ⌈D⌉₊).filter
        (fun d : ℕ => (d : ℝ) < D ∧ Squarefree d ∧ SupportedOn {p : ℕ | 5 ≤ p} d),
        |sieveRem (shiftedSeq t) omegaShifted X d| ≤ (D + 1) * (3 * (X * Real.log X + 1) * D) := by
  classical
  have hLX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hb : 0 ≤ 3 * (X * Real.log X + 1) * D := by positivity
  refine (Finset.sum_le_card_nsmul _ _ (3 * (X * Real.log X + 1) * D) ?_).trans ?_
  · intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨_, hdD, hsq, hsup⟩ := hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hsq.ne_zero.bot_lt
    have h := hR0 d hsq hsup
    have h3 : ((5 / 2 : ℝ)) ^ d.primeFactors.card ≤ (d : ℝ) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (5 / 2 : ℝ) ≤ 5) _).trans
        (pow_le_of_supported 5 (by norm_num) le_rfl d hsq hsup)
    have h4 : X * Real.log X / d + 1 ≤ X * Real.log X + 1 := by
      have : X * Real.log X / d ≤ X * Real.log X := div_le_self (by positivity) hd1
      linarith
    calc |sieveRem (shiftedSeq t) omegaShifted X d|
        ≤ 3 * (X * Real.log X / d + 1) * (5 / 2 : ℝ) ^ d.primeFactors.card := h
      _ ≤ 3 * (X * Real.log X + 1) * d := by
          apply mul_le_mul (by linarith) h3 (by positivity) (by positivity)
      _ ≤ 3 * (X * Real.log X + 1) * D := by
          apply mul_le_mul_of_nonneg_left hdD.le (by positivity)
  · rw [nsmul_eq_mul]
    have hc : ((Finset.range ⌈D⌉₊).filter
        (fun d : ℕ => (d : ℝ) < D ∧ Squarefree d ∧ SupportedOn {p : ℕ | 5 ≤ p} d)).card ≤ ⌈D⌉₊ := by
      calc _ ≤ (Finset.range ⌈D⌉₊).card := Finset.card_filter_le _ _
        _ = ⌈D⌉₊ := Finset.card_range _
    have : ((⌈D⌉₊ : ℕ) : ℝ) ≤ D + 1 := (Nat.ceil_lt_add_one hD).le
    calc (((Finset.range ⌈D⌉₊).filter
        (fun d : ℕ => (d : ℝ) < D ∧ Squarefree d ∧ SupportedOn {p : ℕ | 5 ≤ p} d)).card : ℝ) *
          (3 * (X * Real.log X + 1) * D) ≤ (D + 1) * (3 * (X * Real.log X + 1) * D) := by
          apply mul_le_mul_of_nonneg_right _ hb
          exact (Nat.cast_le.2 hc).trans this
      _ = _ := rfl

open Classical in
private lemma sum_large (t X : ℝ) (ht2 : 2 ≤ t) (hXdef : X = li t / 2) (hXt : X ≤ t)
    (hX1 : 1 ≤ Real.log X) (hhalf : Real.log t / 2 ≤ Real.log X) (h4 : t ≤ 4 * X * Real.log t)
    (s C₁ K₁ : ℝ) (hs : 1 ≤ s) (hC₁ : 0 < C₁)
    (hB : ∑ d ∈ (Finset.range ⌈t ^ (1 / 2 : ℝ) / (4 * Real.log t ^ C₁)⌉₊).filter
          (fun d : ℕ => (d : ℝ) < t ^ (1 / 2 : ℝ) / (4 * Real.log t ^ C₁) ∧ Squarefree d),
          (2 : ℝ) ^ d.primeFactors.card * Ebv t (d * 4) ≤
        K₁ * t / ((Nat.totient 4 : ℝ) * Real.log t ^ (s + 1)))
    (D : ℝ) (hD0 : 0 ≤ D) (hD : D ≤ t ^ (1 / 2 : ℝ) / (4 * Real.log t ^ C₁)) (hDX : D ≤ X ^ (1 / 2 : ℝ)) :
    ∑ d ∈ (Finset.range ⌈D⌉₊).filter
        (fun d : ℕ => (d : ℝ) < D ∧ Squarefree d ∧ SupportedOn {p : ℕ | 5 ≤ p} d),
        |sieveRem (shiftedSeq t) omegaShifted X d| ≤
      (2 * max K₁ 0 + 3 * (4 * s) ^ s) * X / Real.log X ^ s := by
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hLX0 : 0 < Real.log X := by linarith
  have hX0 : 1 ≤ X := by
    by_contra h
    push_neg at h
    have hXpos : 0 < X := by
      by_contra h'
      push_neg at h'
      have : X * Real.log t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h' hlt.le
      nlinarith
    have : Real.log X < 0 := Real.log_neg hXpos h
    linarith
  set Rset := (Finset.range ⌈D⌉₊).filter
        (fun d : ℕ => (d : ℝ) < D ∧ Squarefree d ∧ SupportedOn {p : ℕ | 5 ≤ p} d) with hRset
  set B := (Finset.range ⌈t ^ (1 / 2 : ℝ) / (4 * Real.log t ^ C₁)⌉₊).filter
          (fun d : ℕ => (d : ℝ) < t ^ (1 / 2 : ℝ) / (4 * Real.log t ^ C₁) ∧ Squarefree d) with hBdef
  have hsub : Rset ⊆ B := by
    intro d hd
    rw [hRset, Finset.mem_filter] at hd
    rw [hBdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_ceil.2 (hd.2.1.trans_le hD), hd.2.1.trans_le hD, hd.2.2.1⟩
  have hterm : ∀ d ∈ Rset, |sieveRem (shiftedSeq t) omegaShifted X d| ≤
      (2 : ℝ) ^ d.primeFactors.card * Ebv t (d * 4) + (2 : ℝ) ^ d.primeFactors.card := by
    intro d hd
    rw [hRset, Finset.mem_filter] at hd
    obtain ⟨_, _, hsq, hsup⟩ := hd
    have hd6 := coprime6 d hsq hsup
    have h := hr_eq_3_52_instance t ht2 d hsq hd6
    rw [← hXdef, mul_comm 4 d] at h
    linarith
  have hnn : ∀ d : ℕ, 0 ≤ (2 : ℝ) ^ d.primeFactors.card * Ebv t (d * 4) := fun d =>
    mul_nonneg (by positivity) (Ebv_nonneg t _)
  have hsum1 : ∑ d ∈ Rset, (2 : ℝ) ^ d.primeFactors.card * Ebv t (d * 4) ≤
      K₁ * t / ((Nat.totient 4 : ℝ) * Real.log t ^ (s + 1)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hnn d)).trans hB
  have hsum2 : ∑ d ∈ Rset, (2 : ℝ) ^ d.primeFactors.card ≤ (D + 1) * Real.sqrt D := by
    have hcard : (Rset.card : ℝ) ≤ D + 1 := by
      have hc : Rset.card ≤ ⌈D⌉₊ := by
        calc _ ≤ (Finset.range ⌈D⌉₊).card := Finset.card_filter_le _ _
          _ = ⌈D⌉₊ := Finset.card_range _
      exact (Nat.cast_le.2 hc).trans (Nat.ceil_lt_add_one hD0).le
    refine (Finset.sum_le_card_nsmul _ _ (Real.sqrt D) ?_).trans ?_
    · intro d hd
      rw [hRset, Finset.mem_filter] at hd
      obtain ⟨_, hdD, hsq, hsup⟩ := hd
      have h4d := pow_le_of_supported 4 (by norm_num) (by norm_num) d hsq hsup
      apply Real.le_sqrt_of_sq_le
      calc ((2 : ℝ) ^ d.primeFactors.card) ^ 2 = 4 ^ d.primeFactors.card := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ D := h4d.trans hdD.le
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _)
  -- numerical part
  have hX12 : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX0 (by norm_num)
  have hsqrtD : Real.sqrt D ≤ X ^ (1 / 4 : ℝ) := by
    have : D ≤ (X ^ (1 / 4 : ℝ)) ^ 2 := by
      calc D ≤ X ^ (1 / 2 : ℝ) := hDX
        _ = (X ^ (1 / 4 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    exact Real.sqrt_le_iff.2 ⟨by positivity, this⟩
  have hDp : (D + 1) * Real.sqrt D ≤ 2 * X ^ (3 / 4 : ℝ) := by
    have h1 : D + 1 ≤ 2 * X ^ (1 / 2 : ℝ) := by linarith
    have h2 : X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) = X ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc (D + 1) * Real.sqrt D ≤ (2 * X ^ (1 / 2 : ℝ)) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul h1 hsqrtD (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * X ^ (3 / 4 : ℝ) := by rw [mul_assoc, h2]
  have hs0 : 0 < s := by linarith
  have hLXs : 0 < Real.log X ^ s := Real.rpow_pos_of_pos hLX0 _
  have h34 : X ^ (3 / 4 : ℝ) ≤ (4 * s) ^ s * X / Real.log X ^ s := by
    have h := log_rpow_le (by linarith : 1 ≤ X) hs0 (show (0 : ℝ) < 1 / (4 * s) by positivity)
    have e1 : (1 / (4 * s)) * s = 1 / 4 := by field_simp
    rw [e1] at h
    have e2 : (1 / (4 * s)) ^ s = ((4 * s) ^ s)⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity)]
    rw [e2, div_inv_eq_mul] at h
    rw [le_div_iff₀ hLXs]
    calc X ^ (3 / 4 : ℝ) * Real.log X ^ s ≤ X ^ (3 / 4 : ℝ) * (X ^ (1 / 4 : ℝ) * (4 * s) ^ s) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (4 * s) ^ s * X := by
          have : X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
            rw [← Real.rpow_add (by linarith)]; norm_num
          rw [← mul_assoc, this]; ring
  have hfirst : K₁ * t / ((Nat.totient 4 : ℝ) * Real.log t ^ (s + 1)) ≤ 2 * max K₁ 0 * X / Real.log X ^ s := by
    have hφ4 : (Nat.totient 4 : ℝ) = 2 := by
      have : Nat.totient 4 = 2 := by decide
      rw [this]; norm_num
    rw [hφ4, Real.rpow_add hlt, Real.rpow_one]
    have hLs : 0 < Real.log t ^ s := Real.rpow_pos_of_pos hlt _
    have hLsX : Real.log X ^ s ≤ Real.log t ^ s :=
      Real.rpow_le_rpow hLX0.le (Real.log_le_log (by linarith) hXt) hs0.le
    have hKm : K₁ ≤ max K₁ 0 := le_max_left _ _
    have hKm0 : 0 ≤ max K₁ 0 := le_max_right _ _
    calc K₁ * t / (2 * (Real.log t ^ s * Real.log t)) ≤ max K₁ 0 * t / (2 * (Real.log t ^ s * Real.log t)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hKm ht0.le
      _ ≤ max K₁ 0 * (4 * X * Real.log t) / (2 * (Real.log t ^ s * Real.log t)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left h4 hKm0
      _ = 2 * max K₁ 0 * X / Real.log t ^ s := by field_simp; ring
      _ ≤ 2 * max K₁ 0 * X / Real.log X ^ s :=
          div_le_div_of_nonneg_left (by positivity) hLXs hLsX
  calc ∑ d ∈ Rset, |sieveRem (shiftedSeq t) omegaShifted X d|
      ≤ ∑ d ∈ Rset, ((2 : ℝ) ^ d.primeFactors.card * Ebv t (d * 4) + (2 : ℝ) ^ d.primeFactors.card) :=
        Finset.sum_le_sum hterm
    _ = ∑ d ∈ Rset, (2 : ℝ) ^ d.primeFactors.card * Ebv t (d * 4) +
          ∑ d ∈ Rset, (2 : ℝ) ^ d.primeFactors.card := Finset.sum_add_distrib
    _ ≤ 2 * max K₁ 0 * X / Real.log X ^ s + 2 * ((4 * s) ^ s * X / Real.log X ^ s) := by
        have := hDp.trans (mul_le_mul_of_nonneg_left h34 (by norm_num : (0 : ℝ) ≤ 2))
        linarith [hsum1, hfirst, hsum2]
    _ ≤ (2 * max K₁ 0 + 3 * (4 * s) ^ s) * X / Real.log X ^ s := by
        have hpos : 0 ≤ (4 * s) ^ s * X / Real.log X ^ s := by positivity
        have : (2 * max K₁ 0 + 3 * (4 * s) ^ s) * X / Real.log X ^ s =
            2 * max K₁ 0 * X / Real.log X ^ s + 3 * ((4 * s) ^ s * X / Real.log X ^ s) := by
          field_simp
        rw [this]; linarith

private lemma lower_ratio {X : ℝ} (hX : 1 ≤ X) (hL : 0 < Real.log X) {s : ℝ} (hs : 0 < s) :
    1 / s ^ s ≤ X / Real.log X ^ s := by
  have h := log_rpow_le hX hs (show (0 : ℝ) < 1 / s by positivity)
  have e1 : (1 / s) * s = 1 := by field_simp
  rw [e1, Real.rpow_one, one_div, Real.inv_rpow hs.le, div_inv_eq_mul] at h
  have : 0 < Real.log X ^ s := Real.rpow_pos_of_pos hL _
  have hss : 0 < s ^ s := Real.rpow_pos_of_pos hs _
  rw [div_le_div_iff₀ hss this]
  nlinarith

private lemma D_le (t X C₁ C₀ : ℝ) (hC₁ : 0 < C₁) (hC₀ : C₀ = C₁ + 3) (ht2 : 2 ≤ t) (hXt : X ≤ t) (hX0 : 0 < X)
    (hhalf : Real.log t / 2 ≤ Real.log X)
    (hbig : 2 ^ (C₀ + 2) ≤ Real.log t) :
    X ^ (1 / 2 : ℝ) * Real.log X ^ (-C₀) ≤ t ^ (1 / 2 : ℝ) / (4 * Real.log t ^ C₁) := by
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hh : 0 < Real.log t / 2 := by positivity
  have hC0 : 0 ≤ C₀ := by linarith
  have h2C : (1 : ℝ) ≤ 2 ^ (C₀ + 2) := Real.one_le_rpow (by norm_num) (by linarith)
  have hL1 : 1 ≤ Real.log t := h2C.trans hbig
  have h1 : X ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hX0.le hXt (by norm_num)
  have hLX0 : 0 < Real.log X := lt_of_lt_of_le hh hhalf
  have h2 : Real.log X ^ (-C₀) ≤ 2 ^ C₀ / Real.log t ^ C₀ := by
    rw [Real.rpow_neg hLX0.le]
    have h5 : (Real.log t / 2) ^ C₀ ≤ Real.log X ^ C₀ := Real.rpow_le_rpow hh.le hhalf hC0
    rw [Real.div_rpow hlt.le (by norm_num)] at h5
    have hp2 : 0 < (2 : ℝ) ^ C₀ := by positivity
    have hpL : 0 < Real.log t ^ C₀ := Real.rpow_pos_of_pos hlt _
    calc (Real.log X ^ C₀)⁻¹ ≤ (Real.log t ^ C₀ / 2 ^ C₀)⁻¹ := inv_anti₀ (by positivity) h5
      _ = 2 ^ C₀ / Real.log t ^ C₀ := by rw [inv_div]
  have hLC : Real.log t ^ C₀ = Real.log t ^ C₁ * Real.log t ^ 3 := by
    rw [hC₀, Real.rpow_add hlt]
    congr 1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : (2 : ℝ) ^ (C₀ + 2) = 2 ^ C₀ * 4 := by
    rw [Real.rpow_add (by norm_num)]; norm_num
  have hL3 : Real.log t ≤ Real.log t ^ 3 := by
    have : Real.log t * 1 ≤ Real.log t * (Real.log t ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hlt.le
    nlinarith
  have hp1 : 0 < Real.log t ^ C₁ := Real.rpow_pos_of_pos hlt _
  have h2C0 : 0 < (2 : ℝ) ^ C₀ := by positivity
  have ht12 : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
  have hfin : (2 : ℝ) ^ C₀ / Real.log t ^ C₀ ≤ 1 / (4 * Real.log t ^ C₁) := by
    rw [hLC, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 ^ C₀ * 4 ≤ Real.log t ^ 3 := by rw [← h4]; exact hbig.trans hL3
    nlinarith
  calc X ^ (1 / 2 : ℝ) * Real.log X ^ (-C₀) ≤ t ^ (1 / 2 : ℝ) * (2 ^ C₀ / Real.log t ^ C₀) :=
        mul_le_mul h1 h2 (by positivity) ht12
    _ ≤ t ^ (1 / 2 : ℝ) * (1 / (4 * Real.log t ^ C₁)) := mul_le_mul_of_nonneg_left hfin ht12
    _ = t ^ (1 / 2 : ℝ) / (4 * Real.log t ^ C₁) := by ring

end P245Er1

open P245Er1 in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_shifted_r1 : ∃ t₂ : ℝ, 2 ≤ t₂ ∧ ∀ U' : ℝ, 1 ≤ U' → ∃ C₀ K : ℝ, 0 < C₀ ∧ ∀ t : ℝ, t₂ ≤ t →
    CondR1 (shiftedSeq t) {p : ℕ | 5 ≤ p} omegaShifted (li t / 2) 2 (1 / 2) U' C₀ K := by
  obtain ⟨t₂a, ht₂a, hf⟩ := L2MinusVanishing.p245e_li_facts
  obtain ⟨t₂b, ht₂b, hr0⟩ := L2MinusVanishing.p245e_shifted_r0
  refine ⟨max (max t₂a t₂b) (Real.exp 2), le_trans ht₂a ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro U' hU'
  obtain ⟨C₁, hC₁, K₁, h43⟩ := L2MinusVanishing.lemma_4_3_bombieri_instance (U' + 3) (by linarith)
  set s : ℝ := 2 + U' with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  set C₀ : ℝ := C₁ + 3 with hC₀
  set T : ℝ := max (max (max t₂a t₂b) (Real.exp 2)) (Real.exp (2 ^ (C₀ + 2))) with hT
  have hTpos : 2 ≤ T := le_trans ht₂a (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  set M : ℝ := (T + 1) * (3 * (T * Real.log T + 1) * T) with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    positivity
  refine ⟨C₀, max (2 * max K₁ 0 + 3 * (4 * s) ^ s) (M * s ^ s), by linarith, ?_⟩
  intro t ht
  have ht2a : t₂a ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht2b : t₂b ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have hte : Real.exp 2 ≤ t := le_trans (le_max_right _ _) ht
  have ht2 : 2 ≤ t := le_trans ht₂a ht2a
  obtain ⟨hX1, hXt, hhalf, h8, h4⟩ := hf t ht2a
  set X := li t / 2 with hX
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog2 : 2 ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos 2) hte
    rwa [Real.log_exp] at this
  have hXpos : 0 < X := by
    by_contra h
    push_neg at h
    have : X * Real.log t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hlt.le
    linarith
  have hX0 : 1 ≤ X := by
    by_contra h
    push_neg at h
    have : Real.log X < 0 := Real.log_neg hXpos h
    linarith
  have hLX0 : 0 < Real.log X := by linarith
  have hDX : X ^ (1 / 2 : ℝ) * Real.log X ^ (-C₀) ≤ X ^ (1 / 2 : ℝ) := by
    have : Real.log X ^ (-C₀) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    calc _ ≤ X ^ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := mul_one _
  have hD0 : 0 ≤ X ^ (1 / 2 : ℝ) * Real.log X ^ (-C₀) := by positivity
  have hlow := lower_ratio hX0 hLX0 hs0
  unfold CondR1
  have hsplus : (2 : ℝ) + U' = s := rfl
  rw [hsplus]
  by_cases hbig : T ≤ t
  · -- large regime
    have hbigL : 2 ^ (C₀ + 2) ≤ Real.log t := by
      have h1 : Real.exp (2 ^ (C₀ + 2)) ≤ t := (le_max_right _ _).trans hbig
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have hDle := D_le t X C₁ C₀ hC₁ rfl ht2 hXt hXpos hhalf hbigL
    have hB := h43 t ht2 (by nlinarith)
    have e : U' + 3 = s + 1 := by rw [hs]; ring
    rw [e] at hB
    have hL := sum_large t X ht2 hX hXt hX1 hhalf h4 s C₁ K₁ hs1 hC₁ hB _ hD0 hDle hDX
    refine hL.trans ?_
    have hX0' : 0 ≤ X := hXpos.le
    have hLs : 0 < Real.log X ^ s := Real.rpow_pos_of_pos hLX0 _
    rw [div_le_div_iff_of_pos_right hLs]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hX0'
  · -- small regime
    push_neg at hbig
    have hR0 := hr0 t ht2b
    have hsm := sum_small t X hX0 hR0 _ hD0
    refine hsm.trans ?_
    have hXT : X ≤ T := hXt.trans hbig.le
    have hLXT : Real.log X ≤ Real.log T := Real.log_le_log hXpos (hXT)
    have hDT : X ^ (1 / 2 : ℝ) * Real.log X ^ (-C₀) ≤ T := by
      refine hDX.trans ?_
      calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX0 (by norm_num)
        _ = X := Real.rpow_one X
        _ ≤ T := hXT
    have hlogT : 0 ≤ Real.log X := hLX0.le
    have hb : (X ^ (1 / 2 : ℝ) * Real.log X ^ (-C₀) + 1) *
        (3 * (X * Real.log X + 1) * (X ^ (1 / 2 : ℝ) * Real.log X ^ (-C₀))) ≤ M := by
      rw [hM]
      have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      have hTT : 0 ≤ T := by linarith
      apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
      apply mul_le_mul _ hDT hD0 (by positivity)
      have : X * Real.log X ≤ T * Real.log T :=
        mul_le_mul hXT hLXT hlogT (by linarith)
      linarith
    calc _ ≤ M := hb
      _ = M * s ^ s * (1 / s ^ s) := by field_simp
      _ ≤ M * s ^ s * (X / Real.log X ^ s) := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ max (2 * max K₁ 0 + 3 * (4 * s) ^ s) (M * s ^ s) * (X / Real.log X ^ s) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
