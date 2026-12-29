/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217e_kbound`, Prove2Me theorem 2772bae6-7289-5bf6-bb6e-b3c50f5a09e6
  https://prove2.me/theorems/2772bae6-7289-5bf6-bb6e-b3c50f5a09e6
Submission 18a96bb8-3a6e-4bad-ae47-d819e87231e6 by vincentmele,
  submitted 2026-12-25 04:41 UTC, accepted 2026-12-25 04:42 UTC.
Statement by vincentmele, published 2026-12-25 04:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:42 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217e_kbound`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace ABCarmichaelOmega

private theorem p217e_kbound_log40500 : 10 ≤ Real.log 40500 := by
  have h1 : Real.log (2 ^ 15) ≤ Real.log 40500 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((2 : ℝ) ^ 15) = 15 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  rw [h2] at h1
  linarith

private theorem p217e_kbound_exp_third : (0.71 : ℝ) ≤ Real.exp (-(1 / 3)) := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpos : 0 < Real.exp (1 / 3) := Real.exp_pos _
  have h4 : Real.exp (1 / 3) < 1.4 := by
    by_contra hcon
    push_neg at hcon
    have h5 : (1.4 : ℝ) ^ 3 ≤ Real.exp (1 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hcon 3
    rw [h3] at h5
    norm_num at h5
    linarith
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hpos]
  nlinarith

private theorem p217e_kbound_main (T K : ℝ) (hT : 135 ≤ T) (hK0 : 0 ≤ K) (hKT : K ≤ T) (kk : ℕ)
    (hk : 8 * Real.log (300 * T) + 1 ≤ kk) :
    60 * ((kk : ℝ) + 1) * K * (0.71 : ℝ) ^ kk ≤ 1 := by
  have hT0 : 0 < T := by linarith
  set s : ℝ := Real.log (300 * T) with hs
  have hs10 : 10 ≤ s := by
    have h1 : Real.log 40500 ≤ s := by
      rw [hs]; exact Real.log_le_log (by norm_num) (by linarith)
    have := p217e_kbound_log40500
    linarith
  have hkk0 : (0 : ℝ) ≤ kk := by positivity
  have hP : (0.71 : ℝ) ^ kk ≤ Real.exp (-((kk : ℝ) / 3)) := by
    have : (0.71 : ℝ) ^ kk ≤ (Real.exp (-(1 / 3))) ^ kk :=
      pow_le_pow_left₀ (by norm_num) p217e_kbound_exp_third kk
    rw [← Real.exp_nat_mul] at this
    calc (0.71 : ℝ) ^ kk ≤ Real.exp (kk * (-(1 / 3))) := this
      _ = Real.exp (-((kk : ℝ) / 3)) := by congr 1; ring
  have hk1 : (kk : ℝ) + 1 ≤ 6 * Real.exp ((kk : ℝ) / 6) := by
    have := Real.add_one_le_exp ((kk : ℝ) / 6)
    linarith
  have hQ : ((kk : ℝ) + 1) * (0.71 : ℝ) ^ kk ≤ 6 * Real.exp (-((kk : ℝ) / 6)) := by
    calc ((kk : ℝ) + 1) * (0.71 : ℝ) ^ kk
        ≤ (6 * Real.exp ((kk : ℝ) / 6)) * Real.exp (-((kk : ℝ) / 3)) :=
          mul_le_mul hk1 hP (by positivity) (by positivity)
      _ = 6 * Real.exp (-((kk : ℝ) / 6)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hE : Real.exp (-((kk : ℝ) / 6)) ≤ Real.exp (-s) * (1 / 2) := by
    have h1 : Real.exp (-((kk : ℝ) / 6)) ≤ Real.exp (-s + -(s / 3)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_add] at h1
    have h2 : Real.exp (-(s / 3)) ≤ 1 / 2 := by
      have h3 : Real.exp (-(s / 3)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.2 (by linarith)
      have h4 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have h5 : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
      rw [h5] at h3
      have : 1 / Real.exp 1 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hexps : Real.exp (-s) = 1 / (300 * T) := by
    rw [hs, Real.exp_neg, Real.exp_log (by positivity)]
    simp
  have hpow0 : 0 ≤ (0.71 : ℝ) ^ kk := by positivity
  calc 60 * ((kk : ℝ) + 1) * K * (0.71 : ℝ) ^ kk
      = 60 * K * (((kk : ℝ) + 1) * (0.71 : ℝ) ^ kk) := by ring
    _ ≤ 60 * T * (6 * (1 / (300 * T) * (1 / 2))) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hKT (by norm_num)
        · rw [← hexps]; linarith
        · positivity
        · positivity
    _ ≤ 1 := by
        have : 60 * T * (6 * (1 / (300 * T) * (1 / 2))) = 3 / 5 := by
          field_simp; norm_num
        rw [this]; norm_num

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217e_kbound (T K : ℝ) (hT : 135 ≤ T) (hK0 : 0 ≤ K) (hKT : K ≤ T) (k : ℕ)
    (hk : 8 * Real.log (300 * T) + 1 ≤ k) :
    60 * ((k : ℝ) + 1) * K * (0.71 : ℝ) ^ k ≤ 1 :=
  p217e_kbound_main T K hT hK0 hKT k hk
