/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_ctrl_power`, Prove2Me theorem 8c8a3909-0908-5c46-a4f6-ef57a68b59f0
  https://prove2.me/theorems/8c8a3909-0908-5c46-a4f6-ef57a68b59f0
Submission 1f3aaf87-6711-495c-a533-623616945fa3 by vincentmele,
  submitted 2026-12-27 13:26 UTC, accepted 2026-12-27 13:30 UTC.
Statement by vincentmele, published 2026-12-27 13:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_ctrl_power`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244g_asym
import Theorems.Thm_GP2aLowerHalf_p244g_ctrlhyp

open GP2aLowerHalf

private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have h2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith

private lemma four_lt_exp_two : 4 < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith

private lemma log_three_le_two : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  linarith

set_option maxHeartbeats 1000000 in
/-- The hypotheses of Proposition 8.1 at a scale `Y` where the modulus and the number of factors are powers of `Y`:
`η = Y^{−1/100}`, `N ≥ Y^{24/25}`, `log M ≤ Y^σ` with `σ < 2/5`, `Y^{2/5} ≤ R ≤ Y^{2/5} + 1`. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_ctrl_power (C₁ X₀ σ : ℝ) (hC₁ : 1 ≤ C₁) (hσ₀ : 0 ≤ σ) (hσ : σ < 2 / 5) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ (P : Finset ℕ) (M R : ℕ),
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) → Y ^ (24 / 25 : ℝ) ≤ P.card →
      1 ≤ M → (∀ p ∈ P, (p - 1) ∣ M) → Real.log M ≤ Y ^ σ →
      Y ^ (2 / 5 : ℝ) ≤ R → (R : ℝ) ≤ Y ^ (2 / 5 : ℝ) + 1 →
      CtrlHyp C₁ X₀ Y (Y ^ (-(1 / 100 : ℝ))) P M R ∧
        (ctrlKappa Y (Y ^ (-(1 / 100 : ℝ))) P.card : ℝ) ≤ 7 * Real.log Y ∧
        Real.log (ctrlD Y (Y ^ (-(1 / 100 : ℝ))) P.card M) ≤ Y ^ σ + 7 * Real.log Y ^ 2 := by
  obtain ⟨asym1, asym2, -⟩ := p244g_asym
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (2 / 5 - σ) / 2 := ⟨_, rfl⟩
  obtain ⟨σ', hσ'⟩ : ∃ s : ℝ, s = σ + τ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have hσ'4 : σ' < 2 / 5 := by rw [hσ', hτ]; linarith
  have hτσ : τ ≤ σ' := by rw [hσ']; linarith
  have h2τ : 2 * τ ≤ 2 / 5 := by rw [hτ]; linarith
  obtain ⟨T0, -, hT0⟩ := asym2 1 (τ / 3) (by linarith)
  obtain ⟨T1, -, hT1⟩ := asym1 92 σ' (19 / 20) (by linarith)
  obtain ⟨T2, -, hT2⟩ := asym1 (10 ^ 5 * C₁) (9 / 10) (47 / 50) (by norm_num)
  obtain ⟨T3, -, hT3⟩ := asym1 2560 τ 1 (by linarith)
  obtain ⟨T4, -, hT4⟩ := asym1 854 σ' 1 (by linarith)
  obtain ⟨T5, -, hT5⟩ := asym1 18 τ (2 / 5) (by linarith)
  obtain ⟨T6, -, hT6⟩ := asym1 4 (2 / 5) (19 / 20) (by norm_num)
  obtain ⟨T7, -, hT7⟩ := asym1 2100 (σ' + 2 / 5) (24 / 25) (by linarith)
  obtain ⟨T8, -, hT8⟩ := asym1 2 (4 / 5) (47 / 50) (by norm_num)
  obtain ⟨T9, -, hT9⟩ := asym1 100 σ' (2 / 5) hσ'4
  obtain ⟨T10, -, hT10⟩ := asym1 2 (2 / 5) 1 (by norm_num)
  refine ⟨max (max (max (max T0 T1) (max T2 T3)) (max (max T4 T5) (max T6 T7)))
    (max (max T8 T9) (max T10 (max (max X₀ 16) (Real.exp 400)))), fun Y hY P M R hP hN hM hPM hW hR1 hR2 => ?_⟩
  obtain ⟨⟨⟨⟨h0, h1⟩, h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩, ⟨h8, h9⟩, h10, hYX, hYe⟩ := by
    simpa only [max_le_iff] using hY
  have hYX' : max X₀ 16 ≤ Y := max_le hYX.1 hYX.2
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hYe
  have hY1 : 1 ≤ Y := by linarith [hYX.2]
  have hlam : 400 ≤ Real.log Y := by rw [Real.le_log_iff_exp_le hY0]; exact hYe
  have mono : ∀ p q : ℝ, p ≤ q → Y ^ p ≤ Y ^ q := fun p q h => Real.rpow_le_rpow_of_exponent_le hY1 h
  have radd : ∀ p q : ℝ, Y ^ p * Y ^ q = Y ^ (p + q) := fun p q => (Real.rpow_add hY0 p q).symm
  -- the abbreviations
  obtain ⟨lam, hlamd⟩ : ∃ t : ℝ, t = Real.log Y := ⟨_, rfl⟩
  rw [← hlamd] at hlam
  have hlam1 : 1 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  obtain ⟨u, hu⟩ : ∃ t : ℝ, t = Y ^ τ := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact Real.one_le_rpow hY1 hτ0.le
  have hl3u : lam ^ 3 ≤ u := by
    have h := hT0 Y h0
    rw [one_mul, ← hlamd] at h
    have h' := pow_le_pow_left₀ hlam0.le h 3
    rw [← Real.rpow_natCast (Y ^ (τ / 3)) 3, ← Real.rpow_mul hY0.le] at h'
    have e : τ / 3 * ((3 : ℕ) : ℝ) = τ := by push_cast; ring
    rw [e] at h'
    rw [hu]; exact h'
  have hlu : lam ≤ u := by
    have := pow_le_pow_right₀ hlam1 (show 1 ≤ 3 by norm_num)
    rw [pow_one] at this; linarith
  have hl2u : lam ^ 2 ≤ u := by
    have := pow_le_pow_right₀ hlam1 (show 2 ≤ 3 by norm_num)
    linarith
  have hσ'0 : 0 ≤ Y ^ σ' := Real.rpow_nonneg hY0.le _
  have hσ'40 : 0 ≤ Y ^ (σ' + 2 / 5) := Real.rpow_nonneg hY0.le _
  have h94 : 0 < Y ^ (47 / 50 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have huσ' : u ≤ Y ^ σ' := by rw [hu]; exact mono _ _ hτσ
  have hu4 : u ≤ Y ^ (2 / 5 : ℝ) := by rw [hu]; exact mono _ _ (by linarith)
  have hWσ' : Y ^ σ ≤ Y ^ σ' := mono _ _ (by rw [hσ']; linarith)
  have huW : u * Y ^ σ = Y ^ σ' := by rw [hu, radd, hσ', add_comm]
  have huu : u * u ≤ Y ^ (2 / 5 : ℝ) := by rw [hu, radd]; exact mono _ _ (by linarith)
  have hW0 : 0 ≤ Y ^ σ := Real.rpow_nonneg hY0.le σ
  have hη0 : 0 < Y ^ (-(1 / 100 : ℝ)) := Real.rpow_pos_of_pos hY0 _
  have hηN : Y ^ (19 / 20 : ℝ) ≤ Y ^ (-(1 / 100 : ℝ)) * P.card := by
    calc Y ^ (19 / 20 : ℝ) = Y ^ (-(1 / 100 : ℝ)) * Y ^ (24 / 25 : ℝ) := by rw [radd]; norm_num
      _ ≤ Y ^ (-(1 / 100 : ℝ)) * P.card := mul_le_mul_of_nonneg_left hN hη0.le
  have hη2N : Y ^ (47 / 50 : ℝ) ≤ (Y ^ (-(1 / 100 : ℝ))) ^ 2 * P.card := by
    calc Y ^ (47 / 50 : ℝ) = (Y ^ (-(1 / 100 : ℝ))) ^ 2 * Y ^ (24 / 25 : ℝ) := by
          rw [sq, radd, radd]; norm_num
      _ ≤ (Y ^ (-(1 / 100 : ℝ))) ^ 2 * P.card := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
  -- `S = 21λ + 2W/λ ≤ 23 Y^{σ'}` and `N̄ ≥ N/2`
  have hS : 21 * lam + 2 * Y ^ σ / lam ≤ 23 * Y ^ σ' := by
    have : 2 * Y ^ σ / lam ≤ 2 * Y ^ σ := by
      rw [div_le_iff₀ hlam0]; exact le_mul_of_one_le_right (by linarith) hlam1
    linarith
  have hS0 : 0 ≤ 21 * lam + 2 * Y ^ σ / lam := by
    have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hW0) hlam0.le
    linarith
  have hT1' := hT1 Y h1
  have h95 : Y ^ (19 / 20 : ℝ) ≤ Y ^ (24 / 25 : ℝ) := mono _ _ (by norm_num)
  have hNbar : (P.card : ℝ) / 2 ≤ P.card - 21 * lam - 2 * Y ^ σ / lam := by linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h4p : 0 < Y ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hRle : (R : ℝ) ≤ 2 * Y ^ (2 / 5 : ℝ) := by
    have : (1 : ℝ) ≤ Y ^ (2 / 5 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    linarith
  have hT3' := hT3 Y h3
  have hT5' := hT5 Y h5
  rw [Real.rpow_one] at hT3'
  rw [← hu] at hT3' hT5'
  have hlY : Real.log Y = lam := hlamd.symm
  have hηγ : Y ^ (-(1 / 100 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_def_of_pos hY0, show (1 : ℝ) / 4 = Real.exp (-Real.log 4) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    refine Real.exp_le_exp.2 ?_
    have : Real.log 4 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact four_lt_exp_two
    rw [hlY]; linarith
  have hlog3 := log_three_le_two
  have hlog30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  subst hlamd
  refine p244g_ctrlhyp C₁ X₀ (1 / 100) Y (Y ^ σ) P M R hC₁ (by norm_num) hYX' (by linarith) hηγ
    (by linarith) hP hM hPM hW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- c1
    linarith
  · -- c2a
    have e1 : Real.log Y ^ 2 * (Real.log 3 + Y ^ σ + 7 * Real.log Y ^ 2) ≤ 10 * Y ^ (2 / 5 : ℝ) := by
      have a1 : Real.log Y ^ 2 * (Real.log 3 + Y ^ σ + 7 * Real.log Y ^ 2) ≤ u * (2 + Y ^ σ + 7 * u) :=
        mul_le_mul hl2u (by linarith) (by have := sq_nonneg (Real.log Y); linarith) (by linarith)
      have a2 : u * (2 + Y ^ σ + 7 * u) = 2 * u + u * Y ^ σ + 7 * (u * u) := by ring
      have a3 : Y ^ σ' ≤ Y ^ (2 / 5 : ℝ) := mono _ _ hσ'4.le
      linarith
    have e2 : 10 ^ 4 * C₁ * Real.sqrt Y * (10 * Y ^ (2 / 5 : ℝ)) = 10 ^ 5 * C₁ * Y ^ (9 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have : Y ^ (1 / 2 : ℝ) * Y ^ (2 / 5 : ℝ) = Y ^ (9 / 10 : ℝ) := by rw [radd]; norm_num
      rw [← this]; ring
    have e3 := hT2 Y h2
    have e4 : 10 ^ 4 * C₁ * Real.sqrt Y * (Real.log Y ^ 2 * (Real.log 3 + Y ^ σ + 7 * Real.log Y ^ 2)) ≤
        10 ^ 4 * C₁ * Real.sqrt Y * (10 * Y ^ (2 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left e1 (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    calc 10 ^ 4 * C₁ * Real.sqrt Y * Real.log Y ^ 2 * (Real.log 3 + Y ^ σ + 7 * Real.log Y ^ 2)
        = 10 ^ 4 * C₁ * Real.sqrt Y * (Real.log Y ^ 2 * (Real.log 3 + Y ^ σ + 7 * Real.log Y ^ 2)) := by ring
      _ ≤ 10 ^ 5 * C₁ * Y ^ (9 / 10 : ℝ) := by rw [← e2]; exact e4
      _ ≤ Y ^ (47 / 50 : ℝ) := e3
      _ ≤ (Y ^ (-(1 / 100 : ℝ))) ^ 2 * P.card := hη2N
  · -- c2b
    have : Real.log Y ^ 3 ≤ u := hl3u
    linarith
  · -- c2c
    have h' := hT4 Y h4
    rw [Real.rpow_one] at h'
    have : Real.log Y * Y ^ σ ≤ Y ^ σ' := by
      rw [← huW]; exact mul_le_mul_of_nonneg_right hlu hW0
    linarith
  · -- c3a
    linarith
  · -- c3b
    have h' := hT6 Y h6
    have h'' : Y ^ (-(1 / 100 : ℝ)) * ((P.card : ℝ) / 2) ≤
        Y ^ (-(1 / 100 : ℝ)) * (P.card - 21 * Real.log Y - 2 * Y ^ σ / Real.log Y) :=
      mul_le_mul_of_nonneg_left hNbar hη0.le
    linarith
  · -- c3c
    have h' := hT7 Y h7
    have e1 : 4 * (21 * Real.log Y + 2 * Y ^ σ / Real.log Y) * R ≤ 4 * (23 * Y ^ σ') * (2 * Y ^ (2 / 5 : ℝ)) :=
      mul_le_mul (by linarith) hRle hR0 (by linarith)
    have e2 : 4 * (23 * Y ^ σ') * (2 * Y ^ (2 / 5 : ℝ)) = 184 * Y ^ (σ' + 2 / 5) := by rw [← radd]; ring
    linarith
  · -- c3d
    have h' := hT8 Y h8
    have e1 : (R : ℝ) ^ 2 ≤ 4 * Y ^ (4 / 5 : ℝ) := by
      have := pow_le_pow_left₀ hR0 hRle 2
      have e : (2 * Y ^ (2 / 5 : ℝ)) ^ 2 = 4 * Y ^ (4 / 5 : ℝ) := by
        rw [mul_pow, sq (Y ^ (2 / 5 : ℝ)), radd]; norm_num
      linarith
    have e2 : 5 * (Y ^ (-(1 / 100 : ℝ))) ^ 2 * ((P.card : ℝ) / 2) ≤
        5 * (Y ^ (-(1 / 100 : ℝ))) ^ 2 * (P.card - 21 * Real.log Y - 2 * Y ^ σ / Real.log Y) :=
      mul_le_mul_of_nonneg_left hNbar (by positivity)
    linarith
  · -- c4
    have hA : Real.log (40 * Real.exp 2 * (7 * Real.log Y + 1)) ≤ Real.log Y := by
      apply Real.log_le_log (mul_pos (by positivity) (by linarith))
      have e : 40 * Real.exp 2 * (7 * Real.log Y + 1) ≤ 320 * (8 * u) :=
        mul_le_mul (by linarith [exp_two_lt_eight]) (by linarith) (by linarith) (by norm_num)
      linarith
    have hB : 1 / 2 * Real.log R ≤ Real.log Y := by
      have hRpos : (0 : ℝ) < R := lt_of_lt_of_le h4p hR1
      have h' := hT10 Y h10
      rw [Real.rpow_one] at h'
      have := Real.log_le_log hRpos (show (R : ℝ) ≤ Y by linarith)
      have : 0 ≤ Real.log R := Real.log_nonneg (by linarith [Real.one_le_rpow hY1 (show (0 : ℝ) ≤ 2 / 5 by norm_num)])
      linarith
    have hL : Real.log (40 * Real.exp 2 * (7 * Real.log Y + 1)) + (Y ^ σ + 7 * Real.log Y ^ 2) +
        1 / 2 * Real.log R ≤ 10 * Y ^ σ' := by
      have : Real.log Y ^ 2 ≤ u := hl2u
      linarith
    have hT9' := hT9 Y h9
    have hf1 : Y ^ (2 / 5 : ℝ) / 2 ≤ 3 / 4 * R - 7 * Real.log Y / 2 - 1 := by linarith
    have hf2 : 1 ≤ 1 / 100 * Real.log Y - Real.log 3 := by linarith
    have hf0 : 0 ≤ Y ^ (2 / 5 : ℝ) / 2 := by positivity
    have hprod : Y ^ (2 / 5 : ℝ) / 2 * 1 ≤ (3 / 4 * R - 7 * Real.log Y / 2 - 1) *
        (1 / 100 * Real.log Y - Real.log 3) := mul_le_mul hf1 hf2 (by norm_num) (by linarith)
    linarith
