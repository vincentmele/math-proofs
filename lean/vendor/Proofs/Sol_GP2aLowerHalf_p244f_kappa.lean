/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_kappa`, Prove2Me theorem dc8240fa-ba2e-50cb-b830-63d1c41f4050
  https://prove2.me/theorems/dc8240fa-ba2e-50cb-b830-63d1c41f4050
Submission bf4b8c87-cbff-4246-a539-22dc24d8fdf1 by vincentmele,
  submitted 2026-12-27 13:12 UTC, accepted 2026-12-27 13:15 UTC.
Statement by vincentmele, published 2026-12-27 12:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_kappa`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

private theorem p244f_kappa_ge (Y η : ℝ) (N : ℕ) : 35 ≤ ctrlKappa Y η N := by
  have hK : 1 ≤ max (ctrlK Y η N) 1 := le_max_right _ _
  have h300 : (17 : ℝ) / 3 < Real.log 300 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp 17 < 27000000 := by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp 17 = Real.exp 1 ^ 17 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc Real.exp 1 ^ 17 < (2.7182818286 : ℝ) ^ 17 :=
            pow_lt_pow_left₀ this (Real.exp_pos 1).le (by norm_num)
        _ < 27000000 := by norm_num
    have h3 : Real.exp (17 / 3) ^ 3 = Real.exp 17 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp (17 / 3) ^ 3 < (300 : ℝ) ^ 3 := by rw [h3]; norm_num; linarith
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h4
  have hlog : Real.log 300 ≤ Real.log (300 * max (ctrlK Y η N) 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  unfold ctrlKappa
  have : 34 < ⌈6 * Real.log (300 * max (ctrlK Y η N) 1)⌉₊ := by
    rw [Nat.lt_ceil]; push_cast; linarith
  omega

private theorem p244f_poly_bound (n : ℕ) (hn : 35 ≤ n) : ((n : ℝ) + 1) * (0.852 : ℝ) ^ n ≤ 3 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (35 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]; push_cast
    nlinarith [pow_pos (show (0 : ℝ) < 0.852 by norm_num) n]

private theorem p244f_kappa_d (Y η : ℝ) (N : ℕ) :
    ((ctrlKappa Y η N : ℝ) + 1) * ctrlK Y η N * (0.71 : ℝ) ^ ctrlKappa Y η N ≤ 1 / 100 := by
  have hk := p244f_kappa_ge Y η N
  have hK1 : 1 ≤ max (ctrlK Y η N) 1 := le_max_right _ _
  have hKK : ctrlK Y η N ≤ max (ctrlK Y η N) 1 := le_max_left _ _
  have hceil : 6 * Real.log (300 * max (ctrlK Y η N) 1) ≤ (ctrlKappa Y η N : ℝ) := Nat.le_ceil _
  have hlog : Real.log (300 * max (ctrlK Y η N) 1) ≤ (ctrlKappa Y η N : ℝ) / 6 := by linarith
  have h1 : 300 * max (ctrlK Y η N) 1 ≤ Real.exp ((ctrlKappa Y η N : ℝ) / 6) :=
    (Real.log_le_iff_le_exp (by positivity)).1 hlog
  have h2 : Real.exp (1 / 6) ≤ 6 / 5 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 6) (by norm_num) (by norm_num)
    norm_num at this
    linarith
  have h3 : Real.exp ((ctrlKappa Y η N : ℝ) / 6) = Real.exp (1 / 6) ^ ctrlKappa Y η N := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h4 : Real.exp (1 / 6) ^ ctrlKappa Y η N ≤ (6 / 5 : ℝ) ^ ctrlKappa Y η N :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 _
  have hpow := p244f_poly_bound (ctrlKappa Y η N) hk
  have hK : ctrlK Y η N ≤ (6 / 5 : ℝ) ^ ctrlKappa Y η N / 300 := by linarith
  have hq : (0 : ℝ) ≤ 0.71 ^ ctrlKappa Y η N := by positivity
  have hk0 : (0 : ℝ) ≤ (ctrlKappa Y η N : ℝ) + 1 := by positivity
  calc ((ctrlKappa Y η N : ℝ) + 1) * ctrlK Y η N * (0.71 : ℝ) ^ ctrlKappa Y η N
      ≤ ((ctrlKappa Y η N : ℝ) + 1) * ((6 / 5 : ℝ) ^ ctrlKappa Y η N / 300) *
          (0.71 : ℝ) ^ ctrlKappa Y η N := by gcongr
    _ = ((ctrlKappa Y η N : ℝ) + 1) * (0.852 : ℝ) ^ ctrlKappa Y η N / 300 := by
        rw [show (0.852 : ℝ) = 6 / 5 * 0.71 by norm_num, mul_pow]; ring
    _ ≤ 1 / 100 := by linarith

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_kappa (Y η : ℝ) (N : ℕ) :
    35 ≤ ctrlKappa Y η N ∧
      ((ctrlKappa Y η N : ℝ) + 1) * ctrlK Y η N * (0.71 : ℝ) ^ ctrlKappa Y η N ≤ 1 / 100 :=
  ⟨p244f_kappa_ge Y η N, p244f_kappa_d Y η N⟩
