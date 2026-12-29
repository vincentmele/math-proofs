/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_Kbound`, Prove2Me theorem d9212003-b65b-5ef5-a265-1d81f1436155
  https://prove2.me/theorems/d9212003-b65b-5ef5-a265-1d81f1436155
Submission aff9a58e-6fe5-4f19-959f-e73743efa151 by vincentmele,
  submitted 2026-12-23 04:58 UTC, accepted 2026-12-23 04:58 UTC.
Statement by vincentmele, published 2026-12-23 04:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:58 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_Kbound`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186_log1620 : Real.log 1620 ≤ 11 := by
  have h1 : Real.log 1620 ≤ Real.log (2 ^ 11) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((2 : ℝ) ^ 11) = 11 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h2] at h1
  linarith

private theorem p186_exp_third : (0.71 : ℝ) ≤ Real.exp (-(1 / 3)) := by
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
  first | linarith | nlinarith

private theorem p186_Kbound (x e₁ : ℝ) (hx : 1 < x) (hl : 1 ≤ Real.log x) (he₁ : 0 < e₁) (N : ℝ)
    (hN : x ^ (1 - e₁) ≤ N) (k : ℕ) (hk : 3 * (Real.log 1620 + e₁ * Real.log x) ≤ k) :
    3 / 2 * (15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x)) * (0.71 : ℝ) ^ k ≤ 1 / 8 := by
  have hx0 : 0 < x := by linarith
  have hxe : 0 < x ^ (1 - e₁) := Real.rpow_pos_of_pos hx0 _
  have hN0 : 0 < N := lt_of_lt_of_le hxe hN
  have hxx : x = x ^ e₁ * x ^ (1 - e₁) := by
    rw [← Real.rpow_add hx0]; simp
  have hxe1 : 0 < x ^ e₁ := Real.rpow_pos_of_pos hx0 _
  -- the 0.71^k bound
  have hk1 : (0.71 : ℝ) ^ k ≤ Real.exp (-(k / 3)) := by
    have : (0.71 : ℝ) ^ k ≤ (Real.exp (-(1 / 3))) ^ k :=
      pow_le_pow_left₀ (by norm_num) p186_exp_third k
    rw [← Real.exp_nat_mul] at this
    calc (0.71 : ℝ) ^ k ≤ Real.exp (k * (-(1 / 3))) := this
      _ = Real.exp (-(k / 3)) := by congr 1; ring
  have hk2 : Real.exp (-(k / 3)) ≤ 1 / (1620 * x ^ e₁) := by
    have h1 : Real.exp (-(k / 3)) ≤ Real.exp (-(Real.log 1620 + e₁ * Real.log x)) := by
      apply Real.exp_le_exp.2
      linarith
    have h2 : Real.exp (-(Real.log 1620 + e₁ * Real.log x)) = 1 / (1620 * x ^ e₁) := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hx0,
        mul_comm e₁ (Real.log x)]
      simp
    linarith
  have hfrac : 15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x) ≤ 135 * x ^ e₁ := by
    have hden : x ^ (1 - e₁) ≤ (1 / 3 : ℝ) ^ 2 * N * Real.log x * 9 := by
      have : N * 1 ≤ N * Real.log x := mul_le_mul_of_nonneg_left hl hN0.le
      first | linarith | nlinarith
    have hden0 : 0 < (1 / 3 : ℝ) ^ 2 * N * Real.log x := by
      have : 0 < Real.log x := by linarith
      positivity
    rw [div_le_iff₀ hden0]
    calc 15 * x = 15 * (x ^ e₁ * x ^ (1 - e₁)) := by rw [← hxx]
      _ ≤ 15 * (x ^ e₁ * ((1 / 3 : ℝ) ^ 2 * N * Real.log x * 9)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden hxe1.le) (by norm_num)
      _ = 135 * x ^ e₁ * ((1 / 3 : ℝ) ^ 2 * N * Real.log x) := by ring
  have hpow0 : 0 ≤ (0.71 : ℝ) ^ k := by positivity
  calc 3 / 2 * (15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x)) * (0.71 : ℝ) ^ k
      ≤ 3 / 2 * (135 * x ^ e₁) * (1 / (1620 * x ^ e₁)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by norm_num)) (hk1.trans hk2) hpow0
          (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hxe1.le))
    _ = 1 / 8 := by field_simp; norm_num

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_Kbound (x e₁ : ℝ) (hx : 1 < x) (hl : 1 ≤ Real.log x) (he₁ : 0 < e₁) (N : ℝ)
    (hN : x ^ (1 - e₁) ≤ N) (k : ℕ) (hk : 3 * (Real.log 1620 + e₁ * Real.log x) ≤ k) :
    3 / 2 * (15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x)) * (0.71 : ℝ) ^ k ≤ 1 / 8 :=
  p186_Kbound x e₁ hx hl he₁ N hN k hk
