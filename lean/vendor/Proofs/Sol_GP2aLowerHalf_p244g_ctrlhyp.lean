/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_ctrlhyp`, Prove2Me theorem e0f613f2-c8fd-59d5-b802-08894c327a02
  https://prove2.me/theorems/e0f613f2-c8fd-59d5-b802-08894c327a02
Submission c6e0c0ee-11f0-4f17-af43-fccbb3abf9c0 by vincentmele,
  submitted 2026-12-27 13:17 UTC, accepted 2026-12-27 13:19 UTC.
Statement by vincentmele, published 2026-12-27 13:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_ctrlhyp`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

open GP2aLowerHalf

private lemma log300_lt_six : Real.log 300 < 6 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h6 : (2.7 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h7 : Real.exp 1 ^ 6 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.log_lt_iff_lt_exp (by norm_num), ← h7]
  linarith [show (300 : ℝ) < 2.7 ^ 6 by norm_num]

/-- Sufficient conditions for the hypotheses (C1)–(C4) of Proposition 8.1 at `η = Y^{−γ}`, written with the upper
bounds `κ ≤ 7 log Y`, `ω₀ ≤ 2W/log Y` and `log D ≤ W + 7 (log Y)²` in place of `κ`, `ω₀`, `log D`. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_ctrlhyp (C₁ X₀ γ Y W : ℝ) (P : Finset ℕ) (M R : ℕ)
    (hC₁ : 1 ≤ C₁) (hγ : 0 < γ) (hY : max X₀ 16 ≤ Y) (hL40 : 40 ≤ Real.log Y) (hη : Y ^ (-γ) ≤ 1 / 4)
    (hgl : Real.log 3 ≤ γ * Real.log Y)
    (hP : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) (hM : 1 ≤ M) (hPM : ∀ p ∈ P, (p - 1) ∣ M)
    (hW : Real.log M ≤ W)
    (c1 : 21 * Real.log Y + 2 * W / Real.log Y ≤ Y ^ (-γ) * P.card)
    (c2a : 10 ^ 4 * C₁ * Real.sqrt Y * Real.log Y ^ 2 * (Real.log 3 + W + 7 * Real.log Y ^ 2) ≤
      (Y ^ (-γ)) ^ 2 * P.card)
    (c2b : 882 * Real.log Y ^ 3 ≤ Y) (c2c : 854 * Real.log Y * W ≤ Y)
    (c3a : 14 * Real.log Y ≤ R)
    (c3b : (R : ℝ) ≤ Y ^ (-γ) * (P.card - 21 * Real.log Y - 2 * W / Real.log Y))
    (c3c : 4 * (21 * Real.log Y + 2 * W / Real.log Y) * R ≤
      0.18 * (P.card - 21 * Real.log Y - 2 * W / Real.log Y))
    (c3d : (R : ℝ) ^ 2 ≤ 5 * (Y ^ (-γ)) ^ 2 * (P.card - 21 * Real.log Y - 2 * W / Real.log Y))
    (c4 : Real.log (40 * Real.exp 2 * (7 * Real.log Y + 1)) + (W + 7 * Real.log Y ^ 2) +
        1 / 2 * Real.log R ≤
      (3 / 4 * R - 7 * Real.log Y / 2 - 1) * (γ * Real.log Y - Real.log 3)) :
    CtrlHyp C₁ X₀ Y (Y ^ (-γ)) P M R ∧ (ctrlKappa Y (Y ^ (-γ)) P.card : ℝ) ≤ 7 * Real.log Y ∧
      Real.log (ctrlD Y (Y ^ (-γ)) P.card M) ≤ W + 7 * Real.log Y ^ 2 := by
  set lam := Real.log Y with hlam
  set η := Y ^ (-γ) with hηdef
  set N := P.card with hN
  have hY16 : 16 ≤ Y := le_trans (le_max_right _ _) hY
  have hY0 : 0 < Y := by linarith
  have hlam0 : 0 < lam := by linarith
  have hη0 : 0 < η := Real.rpow_pos_of_pos hY0 _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hW0 : 0 ≤ W := le_trans hlogM hW
  have hsqrt : 1 ≤ Real.sqrt Y := by rw [Real.one_le_sqrt]; linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hC0 : 0 ≤ 10 ^ 4 * C₁ * Real.sqrt Y * lam ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)) (sq_nonneg _)
  -- `η² N ≥ 1`, so `N ≥ 1` and `K ≤ Y`
  have hη2N : 1 ≤ η ^ 2 * N := by
    have hl2 : 1 ≤ lam ^ 2 := by nlinarith
    have hl3 : 1 ≤ Real.log 3 + W + 7 * lam ^ 2 := by linarith
    have a1 : 1 ≤ 10 ^ 4 * C₁ := by linarith
    have a2 : 1 ≤ 10 ^ 4 * C₁ * Real.sqrt Y := one_le_mul_of_one_le_of_one_le a1 hsqrt
    have a3 := one_le_mul_of_one_le_of_one_le a2 hl2
    have a4 := one_le_mul_of_one_le_of_one_le a3 hl3
    linarith
  have hNpos : (0 : ℝ) < N := by
    rcases hN0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hη2N
      norm_num at hη2N
  have hden : 0 < η ^ 2 * (N : ℝ) * lam := mul_pos (mul_pos (pow_pos hη0 2) hNpos) hlam0
  have hK : ctrlK Y η N ≤ Y := by
    unfold ctrlK
    rw [div_le_iff₀ hden]
    have h1 : 1 * lam ≤ η ^ 2 * N * lam := mul_le_mul_of_nonneg_right hη2N hlam0.le
    have h2 : 15 ≤ η ^ 2 * N * lam := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hY0.le
    linarith
  -- `κ ≤ 7λ`
  have hκ : (ctrlKappa Y η N : ℝ) ≤ 7 * lam := by
    unfold ctrlKappa
    have hmax : max (ctrlK Y η N) 1 ≤ Y := max_le hK (by linarith)
    have hmax1 : 1 ≤ max (ctrlK Y η N) 1 := le_max_right _ _
    have hlog : Real.log (300 * max (ctrlK Y η N) 1) ≤ Real.log 300 + lam := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith [Real.log_le_log (by linarith) hmax]
    have hnn : 0 ≤ 6 * Real.log (300 * max (ctrlK Y η N) 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 300 * max (ctrlK Y η N) 1 by linarith)
      linarith
    have := Nat.ceil_lt_add_one hnn
    linarith [log300_lt_six]
  have hκ0 : (0 : ℝ) ≤ ctrlKappa Y η N := Nat.cast_nonneg _
  -- `ω₀ ≤ 2W/λ`
  have hω : (ctrlOmega0 Y M : ℝ) ≤ 2 * W / lam := by
    unfold ctrlOmega0
    have hnn : 0 ≤ 2 * Real.log M / Real.log Y := div_nonneg (by linarith) hlam0.le
    refine le_trans (Nat.floor_le hnn) ?_
    exact div_le_div_of_nonneg_right (by linarith) hlam0.le
  have hω0 : (0 : ℝ) ≤ ctrlOmega0 Y M := Nat.cast_nonneg _
  -- `log D ≤ W + 7λ²`
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hDpos : 0 < ctrlD Y η N M := by
    unfold ctrlD
    exact mul_pos (by linarith) (pow_pos hY0 _)
  have hD : Real.log (ctrlD Y η N M) ≤ W + 7 * lam ^ 2 := by
    unfold ctrlD
    rw [Real.log_mul hMne (pow_ne_zero _ hY0.ne'), Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_right hκ hlam0.le
    have h2 : 7 * lam * lam = 7 * lam ^ 2 := by ring
    rw [h2] at h1
    linarith
  -- (C1) and `n'`
  have h3κω : 3 * (ctrlKappa Y η N : ℝ) + ctrlOmega0 Y M ≤ 21 * lam + 2 * W / lam := by linarith
  have hC1 : 3 * (ctrlKappa Y η N : ℝ) + ctrlOmega0 Y M ≤ η * N := le_trans h3κω c1
  have hηN : η * N ≤ N := by
    have := mul_le_mul_of_nonneg_right hη hN0
    linarith
  have hsubN : 3 * ctrlKappa Y η N + ctrlOmega0 Y M ≤ N := by
    have := le_trans hC1 hηN
    exact_mod_cast this
  have hn' : (ctrlNPrime Y η N M : ℝ) = N - 3 * (ctrlKappa Y η N : ℝ) - ctrlOmega0 Y M := by
    unfold ctrlNPrime
    rw [Nat.sub_sub, Nat.cast_sub hsubN]
    push_cast
    ring
  have hn'ge : (N : ℝ) - 21 * lam - 2 * W / lam ≤ (ctrlNPrime Y η N M : ℝ) := by rw [hn']; linarith
  have hlogη : Real.log (1 / η) = γ * lam := by
    rw [one_div, Real.log_inv, hηdef, Real.log_rpow hY0]
    ring
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  refine ⟨⟨⟨hY, hη0, hη, hP, ?_, hM, hPM⟩, hC1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩, hκ, hD⟩
  · have : 0 < N := by exact_mod_cast hNpos
    omega
  · have hlog3D : Real.log (3 * ctrlD Y η N M) ≤ Real.log 3 + W + 7 * lam ^ 2 := by
      rw [Real.log_mul (by norm_num) hDpos.ne']
      linarith
    calc 10 ^ 4 * C₁ * Real.sqrt Y * lam ^ 2 * Real.log (3 * ctrlD Y η N M)
        ≤ 10 ^ 4 * C₁ * Real.sqrt Y * lam ^ 2 * (Real.log 3 + W + 7 * lam ^ 2) :=
          mul_le_mul_of_nonneg_left hlog3D hC0
      _ ≤ η ^ 2 * N := c2a
  · have hκ2 : (ctrlKappa Y η N : ℝ) ^ 2 ≤ (7 * lam) ^ 2 := pow_le_pow_left₀ hκ0 hκ 2
    have h1 := mul_le_mul_of_nonneg_right hκ2 hlam0.le
    have h2 : (7 * lam) ^ 2 * lam = 49 * lam ^ 3 := by ring
    rw [h2] at h1
    linarith
  · have h1 : (ctrlKappa Y η N : ℝ) * ctrlOmega0 Y M ≤ 7 * lam * (2 * W / lam) :=
      mul_le_mul hκ hω hω0 (by linarith)
    have h2 : 7 * lam * (2 * W / lam) = 14 * W := by field_simp; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 hlam0.le
    have h4 : 61 * (ctrlKappa Y η N : ℝ) * ctrlOmega0 Y M * lam =
        61 * ((ctrlKappa Y η N : ℝ) * ctrlOmega0 Y M * lam) := by ring
    have h5 : 14 * W * lam = 14 * (lam * W) := by ring
    rw [h4]
    rw [h5] at h3
    linarith
  · have : (2 * ctrlKappa Y η N : ℝ) ≤ R := by linarith
    exact_mod_cast this
  · calc (R : ℝ) ≤ η * (N - 21 * lam - 2 * W / lam) := c3b
      _ ≤ η * ctrlNPrime Y η N M := mul_le_mul_of_nonneg_left hn'ge hη0.le
  · calc 4 * (3 * (ctrlKappa Y η N : ℝ) + ctrlOmega0 Y M) * R
        ≤ 4 * (21 * lam + 2 * W / lam) * R :=
          mul_le_mul_of_nonneg_right (by linarith) hR0
      _ ≤ 0.18 * (N - 21 * lam - 2 * W / lam) := c3c
      _ ≤ 0.18 * ctrlNPrime Y η N M := by linarith
  · calc (R : ℝ) ^ 2 ≤ 5 * η ^ 2 * (N - 21 * lam - 2 * W / lam) := c3d
      _ ≤ 5 * η ^ 2 * ctrlNPrime Y η N M :=
          mul_le_mul_of_nonneg_left hn'ge (by positivity)
  · have hl1 : Real.log (40 * Real.exp 2 * ((ctrlKappa Y η N : ℝ) + 1)) ≤
        Real.log (40 * Real.exp 2 * (7 * lam + 1)) := by
      apply Real.log_le_log (by positivity)
      have : (0 : ℝ) < 40 * Real.exp 2 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) this.le
    have hr1 : (3 / 4 * R - 7 * lam / 2 - 1) * (γ * lam - Real.log 3) ≤
        (3 / 4 * R - (ctrlKappa Y η N : ℝ) / 2 - 1) * (γ * lam - Real.log 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [hlogη]
    linarith
