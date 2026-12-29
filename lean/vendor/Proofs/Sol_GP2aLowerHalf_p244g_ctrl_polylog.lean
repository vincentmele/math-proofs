/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_ctrl_polylog`, Prove2Me theorem 2c5c9f6c-f57f-59be-ae35-f54d8876f2e7
  https://prove2.me/theorems/2c5c9f6c-f57f-59be-ae35-f54d8876f2e7
Submission e74be09b-2b6c-46a6-8f31-070e0ea651f1 by vincentmele,
  submitted 2026-12-27 13:24 UTC, accepted 2026-12-27 13:27 UTC.
Statement by vincentmele, published 2026-12-27 13:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_ctrl_polylog`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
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

private lemma log_three_le_two : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  linarith

set_option maxHeartbeats 1000000 in
/-- The hypotheses of Proposition 8.1 at a scale `Y` whose modulus and number of factors are powers of `log Y`:
`log M ≤ C (log Y)^B`, `(log Y)^ρ ≤ R ≤ (log Y)^ρ + 1`, with `N ≥ Y^{1/2+3γ}` controllers. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_ctrl_polylog (C₁ X₀ γ C B ρ : ℝ) (hC₁ : 1 ≤ C₁) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1 / 4)
    (hC : 0 ≤ C) (hB : 1 < B) (hρ : 1 < ρ) (hρB : B < ρ + 1) :
    ∃ ℓ₀ : ℝ, ∀ Y : ℝ, 0 < Y → ℓ₀ ≤ Real.log Y → ∀ (P : Finset ℕ) (M R : ℕ),
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) → Y ^ (1 / 2 + 3 * γ) ≤ P.card →
      1 ≤ M → (∀ p ∈ P, (p - 1) ∣ M) → Real.log M ≤ C * Real.log Y ^ B →
      Real.log Y ^ ρ ≤ R → (R : ℝ) ≤ Real.log Y ^ ρ + 1 →
      CtrlHyp C₁ X₀ Y (Y ^ (-γ)) P M R ∧ (ctrlKappa Y (Y ^ (-γ)) P.card : ℝ) ≤ 7 * Real.log Y ∧
        Real.log (ctrlD Y (Y ^ (-γ)) P.card M) ≤ C * Real.log Y ^ B + 7 * Real.log Y ^ 2 := by
  -- the constant `Kb` and the facts about it
  set Kb : ℝ := 10 ^ 5 * C₁ * C + 3 * 10 ^ 6 * C₁ with hKb
  have hCC : C ≤ C₁ * C := by nlinarith
  have hK_a : 10 ^ 4 * C₁ * (9 + C) ≤ Kb := by rw [hKb]; nlinarith
  have hK_b : 2 * (21 + 2 * C) ≤ Kb := by rw [hKb]; nlinarith
  have hK_d : 854 * C ≤ Kb := by rw [hKb]; nlinarith
  have hK_f : 8 * (21 + 2 * C) ≤ 0.09 * Kb := by rw [hKb]; nlinarith
  have hK_g : 2560 ≤ Kb := by rw [hKb]; nlinarith
  have hKb0 : 0 ≤ Kb := by linarith
  obtain ⟨asym1, -, asym3⟩ := p244g_asym
  set q : ℝ := B + ρ + 3 with hq
  set m : ℝ := max B 2 with hm
  obtain ⟨T₁, -, hT₁⟩ := asym3 Kb (2 * q) γ hγ₀
  obtain ⟨T₂, -, hT₂⟩ := asym1 18 1 ρ hρ
  obtain ⟨T₃, -, hT₃⟩ := asym1 ((9 + C) * (4 / γ)) m (ρ + 1) (max_lt hρB (by linarith))
  refine ⟨max (max (max T₁ T₂) (max T₃ 40)) (max (Real.log (max X₀ 16)) (2 * Real.log 4 / γ)),
    fun Y hY hℓ P M R hP hN hM hPM hW hR1 hR2 => ?_⟩
  obtain ⟨⟨⟨hl1, hl2⟩, hl3, hl40⟩, hlX, hlγ⟩ := by simpa only [max_le_iff] using hℓ
  set lam := Real.log Y with hlam
  have hlam1 : 1 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hYe : Y = Real.exp lam := (Real.exp_log hY).symm
  have hrp : ∀ s : ℝ, Y ^ s = Real.exp (s * lam) := fun s => by rw [Real.rpow_def_of_pos hY, mul_comm]
  -- the scale and the threshold
  have hYX : max X₀ 16 ≤ Y := by
    rw [hYe]
    calc max X₀ 16 = Real.exp (Real.log (max X₀ 16)) :=
          (Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right X₀ 16))).symm
      _ ≤ Real.exp lam := Real.exp_le_exp.2 hlX
  have hγl : 2 * Real.log 4 ≤ γ * lam := by
    rw [div_le_iff₀ hγ₀] at hlγ; linarith
  have hlog34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hγlam4 : γ * lam ≤ 1 / 4 * lam := mul_le_mul_of_nonneg_right hγ₁ hlam0.le
  have hγlam0 : 0 < γ * lam := mul_pos hγ₀ hlam0
  have hη : Y ^ (-γ) ≤ 1 / 4 := by
    rw [hrp, show (1 : ℝ) / 4 = Real.exp (-Real.log 4) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.2 (by linarith)
  have hgl : Real.log 3 ≤ γ * lam := by linarith
  -- the powers of `λ` and the one comparison with `e^{γλ}`
  set Q : ℝ := lam ^ q with hQ
  have mono : ∀ x y : ℝ, x ≤ y → lam ^ x ≤ lam ^ y := fun x y h => Real.rpow_le_rpow_of_exponent_le hlam1 h
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hlam1 (by linarith)
  have hQ0 : 0 ≤ Q := by linarith
  have hlQ : lam ≤ Q := by
    have := mono 1 q (by linarith)
    rwa [Real.rpow_one] at this
  have hl2Q : lam ^ 2 ≤ Q := by
    have := mono 2 q (by linarith)
    rwa [show lam ^ (2 : ℝ) = lam ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast lam 2] at this
  have hl3Q : lam ^ 3 ≤ Q := by
    have := mono 3 q (by linarith)
    rwa [show lam ^ (3 : ℝ) = lam ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast lam 3] at this
  have hlBQ : lam ^ B ≤ Q := mono B q (by linarith)
  have hlρQ : lam ^ ρ ≤ Q := mono ρ q (by linarith)
  have hQQ : Q ≤ Q ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hQ0 hQ1
  have hQ2 : Q ^ 2 = lam ^ (2 * q) := by
    rw [hQ, ← Real.rpow_natCast (lam ^ q) 2, ← Real.rpow_mul hlam0.le]
    congr 1
    push_cast
    ring
  have hQ20 : 0 ≤ Q ^ 2 := sq_nonneg Q
  have hKQ : Kb * Q ^ 2 ≤ Real.exp (γ * lam) := by rw [hQ2]; exact hT₁ lam hl1
  have kq : ∀ a : ℝ, a ≤ Kb → a * Q ≤ Real.exp (γ * lam) := fun a ha =>
    le_trans (le_trans (mul_le_mul_of_nonneg_right ha hQ0) (mul_le_mul_of_nonneg_left hQQ hKb0)) hKQ
  have kq2 : ∀ a : ℝ, a ≤ Kb → a * Q ^ 2 ≤ Real.exp (γ * lam) := fun a ha =>
    le_trans (mul_le_mul_of_nonneg_right ha hQ20) hKQ
  -- exponentials
  have he2 : Real.exp (γ * lam) ≤ Real.exp ((1 / 2 + γ) * lam) := Real.exp_le_exp.2 (by linarith)
  have he3 : Real.exp (γ * lam) ≤ Y := by rw [hYe]; exact Real.exp_le_exp.2 (by linarith)
  have he4 : Real.exp ((1 / 2 + γ) * lam) ≤ Real.exp ((1 / 2 + 3 * γ) * lam) :=
    Real.exp_le_exp.2 (by linarith)
  have hNe : Real.exp ((1 / 2 + 3 * γ) * lam) ≤ P.card := by rw [← hrp]; exact hN
  have hγN : Real.exp (γ * lam) ≤ P.card := le_trans he2 (le_trans he4 hNe)
  have hηN : Real.exp ((1 / 2 + 2 * γ) * lam) ≤ Y ^ (-γ) * P.card := by
    rw [hrp]
    calc Real.exp ((1 / 2 + 2 * γ) * lam) = Real.exp (-γ * lam) * Real.exp ((1 / 2 + 3 * γ) * lam) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-γ * lam) * P.card := mul_le_mul_of_nonneg_left hNe (Real.exp_pos _).le
  have he1 : Real.exp (γ * lam) ≤ Real.exp ((1 / 2 + 2 * γ) * lam) := Real.exp_le_exp.2 (by linarith)
  have hη2N : Real.exp ((1 / 2 + γ) * lam) ≤ (Y ^ (-γ)) ^ 2 * P.card := by
    rw [hrp]
    calc Real.exp ((1 / 2 + γ) * lam) = Real.exp (-γ * lam) ^ 2 * Real.exp ((1 / 2 + 3 * γ) * lam) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-γ * lam) ^ 2 * P.card := mul_le_mul_of_nonneg_left hNe (by positivity)
  set W : ℝ := C * lam ^ B with hWdef
  have hW0 : 0 ≤ W := mul_nonneg hC (Real.rpow_nonneg hlam0.le B)
  have hWQ : W ≤ C * Q := mul_le_mul_of_nonneg_left hlBQ hC
  have hWl : 2 * W / lam ≤ 2 * W := by
    rw [div_le_iff₀ hlam0]
    exact le_mul_of_one_le_right (by linarith) hlam1
  have hWl0 : 0 ≤ 2 * W / lam := div_nonneg (by linarith) hlam0.le
  have hsum : 21 * lam + 2 * W / lam ≤ (21 + 2 * C) * Q := by linarith
  have hsmall : 21 * lam + 2 * W / lam ≤ Real.exp (γ * lam) / 2 := by
    have := kq (2 * (21 + 2 * C)) hK_b
    linarith
  have hNbar : (P.card : ℝ) / 2 ≤ P.card - 21 * lam - 2 * W / lam := by linarith
  have hYsq : Real.sqrt Y = Real.exp (1 / 2 * lam) := by rw [Real.sqrt_eq_rpow, hrp]
  have hRQ : (R : ℝ) ≤ 2 * Q := by linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hR18 : 18 * lam ≤ lam ^ ρ := by
    have := hT₂ lam hl2; rwa [Real.rpow_one] at this
  have hlρ0 : 0 < lam ^ ρ := Real.rpow_pos_of_pos hlam0 ρ
  have hRpos : (0 : ℝ) < R := by linarith
  have hYη0 : 0 ≤ Y ^ (-γ) := Real.rpow_nonneg hY.le _
  have hmB : lam ^ B ≤ lam ^ m := mono B m (le_max_left _ _)
  have hm1 : lam ≤ lam ^ m := by
    have := mono 1 m (le_trans (by norm_num) (le_max_right _ _)); rwa [Real.rpow_one] at this
  have hm2 : lam ^ 2 ≤ lam ^ m := by
    have := mono 2 m (le_max_right _ _)
    rwa [show lam ^ (2 : ℝ) = lam ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast lam 2] at this
  have h3ρ : lam ^ (ρ + 1) = lam ^ ρ * lam := Real.rpow_add_one hlam0.ne' ρ
  have hT₃' := hT₃ lam hl3
  clear_value lam Q W Kb q m
  subst hlam
  refine p244g_ctrlhyp C₁ X₀ γ Y W P M R hC₁ hγ₀ hYX hl40 hη hgl hP hM hPM hW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- c1
    linarith
  · -- c2a
    have h2 : Real.log 3 + W + 7 * (Real.log Y) ^ 2 ≤ (9 + C) * Q := by linarith [log_three_le_two]
    have h1 : (Real.log Y) ^ 2 * (Real.log 3 + W + 7 * (Real.log Y) ^ 2) ≤ (9 + C) * Q ^ 2 := by
      calc (Real.log Y) ^ 2 * (Real.log 3 + W + 7 * (Real.log Y) ^ 2) ≤ Q * ((9 + C) * Q) :=
            mul_le_mul hl2Q h2 (by have := sq_nonneg (Real.log Y); linarith) hQ0
        _ = (9 + C) * Q ^ 2 := by ring
    have h3 : 10 ^ 4 * C₁ * ((Real.log Y) ^ 2 * (Real.log 3 + W + 7 * (Real.log Y) ^ 2)) ≤ Real.exp (γ * (Real.log Y)) := by
      have h5 : 10 ^ 4 * C₁ * ((Real.log Y) ^ 2 * (Real.log 3 + W + 7 * (Real.log Y) ^ 2)) ≤
          10 ^ 4 * C₁ * ((9 + C) * Q ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      have h6 := kq2 (10 ^ 4 * C₁ * (9 + C)) hK_a
      linarith
    calc 10 ^ 4 * C₁ * Real.sqrt Y * (Real.log Y) ^ 2 * (Real.log 3 + W + 7 * (Real.log Y) ^ 2)
        = Real.exp (1 / 2 * (Real.log Y)) * (10 ^ 4 * C₁ * ((Real.log Y) ^ 2 * (Real.log 3 + W + 7 * (Real.log Y) ^ 2))) := by
          rw [hYsq]; ring
      _ ≤ Real.exp (1 / 2 * (Real.log Y)) * Real.exp (γ * (Real.log Y)) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp ((1 / 2 + γ) * (Real.log Y)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (Y ^ (-γ)) ^ 2 * P.card := hη2N
  · -- c2b
    have := kq 882 (by linarith)
    linarith
  · -- c2c
    have h1 : (Real.log Y) * W ≤ C * Q ^ 2 := by
      calc (Real.log Y) * W ≤ Q * (C * Q) := mul_le_mul hlQ hWQ hW0 hQ0
        _ = C * Q ^ 2 := by ring
    have h2 := kq2 (854 * C) hK_d
    linarith
  · -- c3a
    linarith
  · -- c3b
    have h2 : Y ^ (-γ) * ((P.card : ℝ) / 2) ≤ Y ^ (-γ) * (P.card - 21 * (Real.log Y) - 2 * W / (Real.log Y)) :=
      mul_le_mul_of_nonneg_left hNbar hYη0
    have h3 := kq 4 (by linarith)
    linarith
  · -- c3c
    have h1 : 4 * (21 * (Real.log Y) + 2 * W / (Real.log Y)) * R ≤ 8 * (21 + 2 * C) * Q ^ 2 := by
      calc 4 * (21 * (Real.log Y) + 2 * W / (Real.log Y)) * R ≤ 4 * ((21 + 2 * C) * Q) * (2 * Q) :=
            mul_le_mul (by linarith) hRQ hR0 (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hQ0))
        _ = 8 * (21 + 2 * C) * Q ^ 2 := by ring
    have h4 : 8 * (21 + 2 * C) * Q ^ 2 ≤ 0.09 * (Kb * Q ^ 2) := by
      have := mul_le_mul_of_nonneg_right hK_f hQ20
      linarith
    linarith
  · -- c3d
    have h1 : (R : ℝ) ^ 2 ≤ 4 * Q ^ 2 := by
      have := pow_le_pow_left₀ hR0 hRQ 2
      linarith
    have h2 := kq2 4 (by linarith)
    have h4 : (Y ^ (-γ)) ^ 2 * ((P.card : ℝ) / 2) ≤ (Y ^ (-γ)) ^ 2 * (P.card - 21 * (Real.log Y) - 2 * W / (Real.log Y)) :=
      mul_le_mul_of_nonneg_left hNbar (sq_nonneg _)
    have h5 := sq_nonneg (R : ℝ)
    have h6 := Real.exp_pos ((1 / 2 + γ) * (Real.log Y))
    linarith
  · -- c4
    have hlogA : Real.log (40 * Real.exp 2 * (7 * (Real.log Y) + 1)) ≤ (Real.log Y) := by
      have h1 : 40 * Real.exp 2 * (7 * (Real.log Y) + 1) ≤ 320 * (8 * Q) :=
        mul_le_mul (by linarith [exp_two_lt_eight]) (by linarith) (by linarith) (by norm_num)
      have h2 := kq 2560 hK_g
      have h3 := Real.log_le_log (mul_pos (by positivity) (by linarith)) (show
        40 * Real.exp 2 * (7 * (Real.log Y) + 1) ≤ Real.exp (γ * (Real.log Y)) by linarith)
      rw [Real.log_exp] at h3
      linarith
    have hlogR : 1 / 2 * Real.log R ≤ (Real.log Y) := by
      have h1 := kq 2 (by linarith)
      have h2 := Real.log_le_log hRpos (show (R : ℝ) ≤ Real.exp (γ * (Real.log Y)) by linarith)
      rw [Real.log_exp] at h2
      linarith
    have hLHS : Real.log (40 * Real.exp 2 * (7 * (Real.log Y) + 1)) + (W + 7 * (Real.log Y) ^ 2) + 1 / 2 * Real.log R ≤
        (9 + C) * (Real.log Y) ^ m := by
      have h3 : W ≤ C * (Real.log Y) ^ m := le_trans hWdef.le (mul_le_mul_of_nonneg_left hmB hC)
      linarith
    have hRHS : γ / 4 * (Real.log Y) ^ (ρ + 1) ≤ (3 / 4 * R - 7 * (Real.log Y) / 2 - 1) * (γ * (Real.log Y) - Real.log 3) := by
      have h1 : (Real.log Y) ^ ρ / 2 ≤ 3 / 4 * R - 7 * (Real.log Y) / 2 - 1 := by linarith
      have h2 : γ * (Real.log Y) / 2 ≤ γ * (Real.log Y) - Real.log 3 := by linarith
      have h4 : 0 ≤ γ * (Real.log Y) / 2 := div_nonneg hγlam0.le (by norm_num)
      have h5 : 0 ≤ 3 / 4 * (R : ℝ) - 7 * (Real.log Y) / 2 - 1 := le_trans (div_nonneg hlρ0.le (by norm_num)) h1
      calc γ / 4 * (Real.log Y) ^ (ρ + 1) = (Real.log Y) ^ ρ / 2 * (γ * (Real.log Y) / 2) := by rw [h3ρ]; ring
        _ ≤ (3 / 4 * R - 7 * (Real.log Y) / 2 - 1) * (γ * (Real.log Y) - Real.log 3) := mul_le_mul h1 h2 h4 h5
    have hmid : (9 + C) * (Real.log Y) ^ m ≤ γ / 4 * (Real.log Y) ^ (ρ + 1) := by
      have h2 : (9 + C) * (4 / γ) * (Real.log Y) ^ m = 4 * ((9 + C) * (Real.log Y) ^ m) / γ := by ring
      rw [h2, div_le_iff₀ hγ₀] at hT₃'
      linarith
    exact le_trans hLHS (le_trans hmid hRHS)
