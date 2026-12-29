/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244j_theta_lower`, Prove2Me theorem 3729a01a-86df-5e88-9dd3-8014ecf29d9c
  https://prove2.me/theorems/3729a01a-86df-5e88-9dd3-8014ecf29d9c
Submission 8c2bd82c-08bc-4eaa-8fda-8dbd15d890b0 by vincentmele,
  submitted 2026-12-27 13:28 UTC, accepted 2026-12-27 13:31 UTC.
Statement by vincentmele, published 2026-12-27 13:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244j_theta_lower`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

open Real Finset

/-- `θ(Y) − θ(Y/8) ≥ Y/3` for `Y ≥ 10^8`, from Mathlib's Chebyshev bounds. -/
private lemma p244jtl_theta_diff (Y : ℝ) (hY : 100000000 ≤ Y) :
    Y / 3 ≤ Chebyshev.theta Y - Chebyshev.theta (Y / 8) := by
  have hY0 : 0 < Y := by linarith
  have hge := Chebyshev.theta_ge' (x := Y) (by linarith)
  have hle := Chebyshev.theta_le_log4_mul_x (x := Y / 8) (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  set s : ℝ := Real.sqrt (Real.sqrt Y) with hs
  have hsY : Real.sqrt Y = s ^ 2 := by rw [hs, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hY4 : Y = s ^ 4 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, ← hsY, Real.sq_sqrt hY0.le]
  have hs100 : 100 ≤ s := by
    rw [hs]
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hs0 : 0 < s := by linarith
  have hlogY : Real.log Y = 4 * Real.log s := by rw [hY4, Real.log_pow]; norm_num
  have hlogs : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hlogY2 : Real.log (Y + 2) ≤ Real.log 2 + Real.log Y := by
    rw [← Real.log_mul (by norm_num) hY0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  -- error terms
  have herr : Real.log 2 + Real.log (Y + 2) + 2 * Real.sqrt Y * Real.log Y ≤ 9 * s ^ 3 := by
    rw [hsY]
    have h1 : 2 * s ^ 2 * Real.log Y ≤ 8 * s ^ 3 := by
      rw [hlogY]; nlinarith
    have h2 : Real.log Y ≤ 4 * s := by rw [hlogY]; linarith
    nlinarith
  have hmain : 9 * s ^ 3 ≤ (18 / 100) * s ^ 4 := by nlinarith
  rw [hlog4] at hle
  nlinarith

/-- One block `(Y/8, Y]` carries `∑ log p / p ≥ 1/3`. -/
private lemma p244jtl_block (Y : ℝ) (hY : 100000000 ≤ Y) :
    1 / 3 ≤ ∑ p ∈ Ioc ⌊Y / 8⌋₊ ⌊Y⌋₊, (if p.Prime then Real.log p / p else 0) := by
  have hY0 : 0 < Y := by linarith
  have hsplit : Chebyshev.theta Y - Chebyshev.theta (Y / 8) =
      ∑ p ∈ Ioc ⌊Y / 8⌋₊ ⌊Y⌋₊, (if p.Prime then Real.log p else 0) := by
    have hfl : ⌊Y / 8⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Chebyshev.theta, Chebyshev.theta, sum_filter, sum_filter,
      ← sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
    ring
  have hpt : ∀ p ∈ Ioc ⌊Y / 8⌋₊ ⌊Y⌋₊,
      (if p.Prime then Real.log p else 0) / Y ≤ (if p.Prime then Real.log p / p else 0) := by
    intro p hp
    rw [mem_Ioc] at hp
    have hpY : (p : ℝ) ≤ Y := (Nat.le_floor_iff hY0.le).1 hp.2
    split_ifs with hpr
    · have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      exact div_le_div_of_nonneg_left (Real.log_nonneg hp1.le) (by linarith) hpY
    · simp
  have h1 := p244jtl_theta_diff Y hY
  rw [hsplit] at h1
  calc (1 : ℝ) / 3 ≤ (∑ p ∈ Ioc ⌊Y / 8⌋₊ ⌊Y⌋₊, (if p.Prime then Real.log p else 0)) / Y := by
        rw [le_div_iff₀ hY0]; linarith
    _ = ∑ p ∈ Ioc ⌊Y / 8⌋₊ ⌊Y⌋₊, (if p.Prime then Real.log p else 0) / Y := by rw [sum_div]
    _ ≤ _ := sum_le_sum hpt

/-- `J` consecutive blocks below `y`. -/
private lemma p244jtl_tele (y : ℝ) (J : ℕ) (hJ : 100000000 * 8 ^ J ≤ y) :
    (J : ℝ) / 3 ≤ ∑ p ∈ Ioc ⌊y / 8 ^ J⌋₊ ⌊y⌋₊, (if p.Prime then Real.log p / p else 0) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h8 : (0 : ℝ) < 8 ^ J := by positivity
    have hJ' : 100000000 * 8 ^ J ≤ y := by
      refine le_trans ?_ hJ
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ J)
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hJ
    have h1 : ⌊y / 8 ^ (J + 1)⌋₊ ≤ ⌊y / 8 ^ J⌋₊ := by
      apply Nat.floor_le_floor
      apply div_le_div_of_nonneg_left hy0.le h8
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ J)
    have h2 : ⌊y / 8 ^ J⌋₊ ≤ ⌊y⌋₊ := by
      apply Nat.floor_le_floor
      exact div_le_self hy0.le (one_le_pow₀ (by norm_num))
    rw [← sum_Ioc_consecutive _ h1 h2]
    have hblk := p244jtl_block (y / 8 ^ J) (by rw [le_div_iff₀ h8]; linarith)
    have hrw : y / 8 ^ J / 8 = y / 8 ^ (J + 1) := by rw [pow_succ]; field_simp
    rw [hrw] at hblk
    push_cast
    linarith [ih hJ']

private lemma p244jtl_main (y w : ℝ) (hw : 5 ≤ w) (hy : 100000000 ≤ y * Real.exp (-w)) :
    w / 20 ≤ ∑ p ∈ (Finset.Ioc ⌊y * Real.exp (-w)⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / p := by
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hl8b : Real.log 8 < (21 / 10) := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [this]; have := Real.log_two_lt_d9; linarith
  set J : ℕ := ⌊w / Real.log 8⌋₊ with hJdef
  have hJw : (J : ℝ) ≤ w / Real.log 8 := Nat.floor_le (by positivity)
  have hJw' : w / Real.log 8 - 1 < J := Nat.sub_one_lt_floor _
  have h8J : (8 : ℝ) ^ J ≤ Real.exp w := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 8), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    rw [le_div_iff₀ hl8] at hJw; linarith
  have hexpw : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
  have hy0 : 0 < y := by
    rcases le_or_gt y 0 with h | h
    · have : y * Real.exp (-w) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
      linarith
    · exact h
  have hyJ : y * Real.exp (-w) ≤ y / 8 ^ J := by
    rw [le_div_iff₀ (by positivity)]
    calc y * Real.exp (-w) * 8 ^ J ≤ y * Real.exp (-w) * Real.exp w := by
          apply mul_le_mul_of_nonneg_left h8J; positivity
      _ = y := by rw [mul_assoc, hexpw, mul_one]
  have hJy : 100000000 * 8 ^ J ≤ y := by
    calc (100000000 : ℝ) * 8 ^ J ≤ y * Real.exp (-w) * 8 ^ J :=
          mul_le_mul_of_nonneg_right hy (by positivity)
      _ ≤ y * Real.exp (-w) * Real.exp w := by
          apply mul_le_mul_of_nonneg_left h8J; positivity
      _ = y := by rw [mul_assoc, hexpw, mul_one]
  have htele := p244jtl_tele y J hJy
  have hsub : ∑ p ∈ Ioc ⌊y / 8 ^ J⌋₊ ⌊y⌋₊, (if p.Prime then Real.log p / p else 0) ≤
      ∑ p ∈ Ioc ⌊y * Real.exp (-w)⌋₊ ⌊y⌋₊, (if p.Prime then Real.log p / p else 0) := by
    apply sum_le_sum_of_subset_of_nonneg
    · apply Finset.Ioc_subset_Ioc_left
      exact Nat.floor_le_floor hyJ
    · intro p _ _
      split_ifs with hpr
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (Nat.cast_nonneg _)
      · exact le_rfl
  rw [sum_filter]
  have hw20 : w / 20 ≤ (J : ℝ) / 3 := by
    have h1 : w / (21 / 10) - 1 < (J : ℝ) := by
      have : w / (21 / 10) ≤ w / Real.log 8 := div_le_div_of_nonneg_left (by linarith) hl8 hl8b.le
      linarith
    linarith
  linarith

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244j_theta_lower (y w : ℝ) (hw : 5 ≤ w) (hy : 100000000 ≤ y * Real.exp (-w)) :
    w / 20 ≤ ∑ p ∈ (Finset.Ioc ⌊y * Real.exp (-w)⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / p :=
  p244jtl_main y w hw hy
