/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_final`, Prove2Me theorem 12991643-b214-54e5-ab86-ecbf5f9b3b8a
  https://prove2.me/theorems/12991643-b214-54e5-ab86-ecbf5f9b3b8a
Submission 48022518-9b6e-4669-8a8c-f72fb7d56fe6 by vincentmele,
  submitted 2026-12-27 13:27 UTC, accepted 2026-12-27 13:28 UTC.
Statement by vincentmele, published 2026-12-27 13:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_final`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244g_asym

open GP2aLowerHalf

/-- The logarithm of the count at two scales: every loss is a power of `Λ` below `Λ`. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_final (E e₁ b ν' q s C : ℝ) (hE : E < e₁) (he₀ : 0 ≤ e₁) (he₁ : e₁ ≤ 1) (hb₀ : 0 ≤ b)
    (hb : b < 1) (hν' : 0 ≤ ν') (hq₀ : 0 ≤ q) (hνq : ν' + q < 1) (hq : 2 * q < 1) (hs : s < 1)
    (hC : 0 ≤ C) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ k R lam W : ℝ, 1 ≤ k → k ≤ Λ ^ b → 1 ≤ R →
      R ≤ Λ ^ ν' + 1 → 0 ≤ lam → lam ≤ C * Λ ^ q → W ≤ C * Λ ^ s →
      E * Λ ≤ e₁ * (Λ - R * lam) - k * Real.log (2 * k) -
        (Real.log 10 + (W + 7 * lam ^ 2) + Real.log (7 * lam + 1) + Real.log R / 2) := by
  set δ : ℝ := (1 - b) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set ps : ℝ := max (max (ν' + q) (b + δ)) (max s (2 * q)) with hps
  have hps1 : ps < 1 := max_lt (max_lt hνq (by rw [hδ]; linarith)) (max_lt hs hq)
  have hp1 : ν' + q ≤ ps := le_trans (le_max_left _ _) (le_max_left _ _)
  have hp2 : b + δ ≤ ps := le_trans (le_max_right _ _) (le_max_left _ _)
  have hp3 : s ≤ ps := le_trans (le_max_left _ _) (le_max_right _ _)
  have hp4 : 2 * q ≤ ps := le_trans (le_max_right _ _) (le_max_right _ _)
  have hp0 : 0 ≤ ps := le_trans (by linarith) hp1
  set K' : ℝ := 2 * C + (1 + 1 / δ) + 3 + C + 7 * C ^ 2 + 7 * C + 1 with hK'
  obtain ⟨T, hT1, hT⟩ := p244g_asym.1 (K' / (e₁ - E)) ps 1 hps1
  refine ⟨T, hT1, fun Λ hΛ k R lam W hk1 hkb hR1 hRν hl0 hlq hWs => ?_⟩
  have hΛ1 : 1 ≤ Λ := le_trans hT1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  have mono : ∀ x y : ℝ, x ≤ y → Λ ^ x ≤ Λ ^ y := fun x y h => Real.rpow_le_rpow_of_exponent_le hΛ1 h
  have hΛps : 1 ≤ Λ ^ ps := Real.one_le_rpow hΛ1 hp0
  have hΛν : 1 ≤ Λ ^ ν' := Real.one_le_rpow hΛ1 hν'
  -- T1: `e₁ R λ ≤ 2C Λ^{ps}`
  have hRlam : R * lam ≤ 2 * C * Λ ^ ps := by
    have h1 : R * lam ≤ (2 * Λ ^ ν') * (C * Λ ^ q) :=
      mul_le_mul (by linarith) hlq hl0 (by positivity)
    have h2 : (2 * Λ ^ ν') * (C * Λ ^ q) = 2 * C * Λ ^ (ν' + q) := by
      rw [Real.rpow_add hΛ0]; ring
    have h3 := mono _ _ hp1
    have h4 : 2 * C * Λ ^ (ν' + q) ≤ 2 * C * Λ ^ ps := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hT1' : e₁ * (R * lam) ≤ 2 * C * Λ ^ ps := by
    have : e₁ * (R * lam) ≤ 1 * (R * lam) :=
      mul_le_mul_of_nonneg_right he₁ (mul_nonneg (by linarith) hl0)
    linarith
  -- T2: `k log(2k) ≤ (1 + 1/δ) Λ^{ps}`
  have hT2 : k * Real.log (2 * k) ≤ (1 + 1 / δ) * Λ ^ ps := by
    have hkb0 : 0 < Λ ^ b := Real.rpow_pos_of_pos hΛ0 b
    have hl2k : Real.log (2 * k) ≤ Real.log (2 * Λ ^ b) := Real.log_le_log (by linarith) (by linarith)
    have hl2k0 : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
    have hlogΛ : Real.log Λ ≤ Λ ^ δ / δ := Real.log_le_rpow_div hΛ0.le hδ0
    have hlogΛ0 : 0 ≤ Real.log Λ := Real.log_nonneg hΛ1
    have hδ1 : 1 ≤ Λ ^ δ := Real.one_le_rpow hΛ1 hδ0.le
    have hl2b : Real.log (2 * Λ ^ b) ≤ (1 + 1 / δ) * Λ ^ δ := by
      rw [Real.log_mul (by norm_num) hkb0.ne', Real.log_rpow hΛ0]
      have hlog2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      have hbl : b * Real.log Λ ≤ Real.log Λ := mul_le_of_le_one_left hlogΛ0 hb.le
      have h5 : Λ ^ δ / δ = 1 / δ * Λ ^ δ := by ring
      rw [h5] at hlogΛ
      linarith
    have h6 : k * Real.log (2 * k) ≤ Λ ^ b * ((1 + 1 / δ) * Λ ^ δ) :=
      mul_le_mul hkb (le_trans hl2k hl2b) hl2k0 hkb0.le
    have h7 : Λ ^ b * ((1 + 1 / δ) * Λ ^ δ) = (1 + 1 / δ) * Λ ^ (b + δ) := by
      rw [Real.rpow_add hΛ0]; ring
    have h8 : (1 + 1 / δ) * Λ ^ (b + δ) ≤ (1 + 1 / δ) * Λ ^ ps :=
      mul_le_mul_of_nonneg_left (mono _ _ hp2) (by positivity)
    linarith
  -- T3–T7
  have hT3 : Real.log 10 ≤ 3 * Λ ^ ps := by
    have h10 : Real.log 10 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      have h5 : (10 : ℝ) < 2.7 ^ 3 := by norm_num
      linarith
    linarith
  have hT4 : W ≤ C * Λ ^ ps := le_trans hWs (mul_le_mul_of_nonneg_left (mono _ _ hp3) hC)
  have hT5 : 7 * lam ^ 2 ≤ 7 * C ^ 2 * Λ ^ ps := by
    have h1 : lam ^ 2 ≤ (C * Λ ^ q) ^ 2 := pow_le_pow_left₀ hl0 hlq 2
    have h2' : (Λ ^ q) ^ 2 = Λ ^ (2 * q) := by
      rw [← Real.rpow_natCast (Λ ^ q) 2, ← Real.rpow_mul hΛ0.le]
      congr 1
      push_cast
      ring
    have h2 : (C * Λ ^ q) ^ 2 = C ^ 2 * Λ ^ (2 * q) := by rw [mul_pow, h2']
    have h3 : C ^ 2 * Λ ^ (2 * q) ≤ C ^ 2 * Λ ^ ps := mul_le_mul_of_nonneg_left (mono _ _ hp4) (by positivity)
    rw [h2] at h1
    linarith
  have hT6 : Real.log (7 * lam + 1) ≤ 7 * C * Λ ^ ps := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 * lam + 1 by linarith)
    have h2 : Λ ^ q ≤ Λ ^ ps := mono _ _ (by linarith)
    have h3 : lam ≤ C * Λ ^ ps := le_trans hlq (mul_le_mul_of_nonneg_left h2 hC)
    linarith
  have hT7 : Real.log R / 2 ≤ Λ ^ ps := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < R by linarith)
    have h2 : Λ ^ ν' ≤ Λ ^ ps := mono _ _ (by linarith)
    linarith
  -- the sum of the losses is at most `K' Λ^{ps} ≤ (e₁ − E) Λ`
  have hsum : e₁ * (R * lam) + k * Real.log (2 * k) +
      (Real.log 10 + (W + 7 * lam ^ 2) + Real.log (7 * lam + 1) + Real.log R / 2) ≤ K' * Λ ^ ps := by
    rw [hK']
    linarith
  have hmain := hT Λ hΛ
  rw [Real.rpow_one] at hmain
  have heE : 0 < e₁ - E := by linarith
  have h1 : K' * Λ ^ ps ≤ (e₁ - E) * Λ := by
    have := mul_le_mul_of_nonneg_left hmain heE.le
    rwa [← mul_assoc, mul_div_cancel₀ _ heE.ne'] at this
  linarith
