/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_numpool`, Prove2Me theorem 2157fc34-f0f5-563d-afc0-f3db65c64bfa
  https://prove2.me/theorems/2157fc34-f0f5-563d-afc0-f3db65c64bfa
Submission 81cab853-7ecb-4b11-95b7-56d545d92605 by vincentmele,
  submitted 2026-12-30 05:04 UTC, accepted 2026-12-30 05:06 UTC.
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:06 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_numpool`;
  17 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

/-! Numerical conditions of the count for one pool. Notation as in `p246f_numscale`: `θ = 1/6 − 2ι`,
`θ' = θ + ι(1/18 − 3ι)`, `ρ' = (1/18 − 3ι)(1 − ι) ≥ 1/20`, `a = 1/5 − 5ι`, `log x = w log y/a`.
For large `y` we have `800 ≤ log y ≤ log x ≤ y²`, `log log y ≥ 4`, `λ ≥ y⁹` (from
`log λ ≥ y^θ/(7 log²⁰ y) ≥ 9 log y`), `log λ ≤ log 2 + 30 y^θ log y ≤ y`, and the pool bound
`C ≥ exp(w(ρ' log y − 21 log log y) − 4 log y) ≥ 800 (H+1) e^{20(log 2 + 30 y^θ log y)} ≥ 800(H+1) λ²⁰`.
Then each conjunct is elementary:
* `400/log x ≤ 1/2`, `(log log x)^{-1/2} ≤ 1/2`;
* `λ H ℓ₀ (2 + log(Lkℓ₀)) ≤ λ²` and `1600 λ H ℓ₀ log x (log log x)³ ≤ λ²` from `log(Lkℓ₀) ≤ 3y²`,
  `log x (log log x)³ ≤ y⁸` and `λ ≥ y⁹ ≥ 1600 H ℓ₀ y⁸`;
* `cos u ≤ 1 − u²/4 ≤ e^{−u²/4}` for `0 < u ≤ 1/2` (from `Real.cos_bound`), so
  `cos(1/(2λ²))^m ≤ exp(−m/(16λ⁴))`; with `m = 16λ⁹` this is `exp(−λ⁵)`;
* `binom(λ¹⁰, 16λ⁹) ≤ λ^{160λ⁹}` and `(1 − 1/D)^M ≤ e^{−M/D}` with `M ≥ λ¹⁰/2`, `D = log x ≤ y²`,
  `log λ ≤ y`, `λ ≥ 640 y³`;
* `C − A ≥ 4`, `J' ≤ (C − A)^ι ≤ √(C − A)`, so `(1/2 + ι)J' ≤ (C − A)/2`;
* each error term is `≤ exp(−λ⁵)` (using `J' ≥ λ²⁰`, `ιλ ≥ 1`), and
  `8 L k ℓ₀ J'^{λ²+1} ≤ 8 exp(3y² + (λ²+1)ι y) ≤ exp(λ⁵)` because `log J' ≤ ι log(C − A) ≤ ι y`;
* `A λ¹⁰ ≤ H λ²⁰ ≤ C/4`. -/

namespace P246fNumpool
open Filter

private lemma ev_logpow_le (α : ℝ) (hα : 0 < α) (k : ℕ) (c : ℝ) :
    ∀ᶠ y : ℝ in atTop, c * Real.log y ^ k ≤ y ^ α := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hα).def (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 0, eventually_gt_atTop 0]
    with y hy hl hy0
  have hk : 0 ≤ Real.log y ^ k := pow_nonneg hl k
  have hp : 0 ≤ y ^ α := Real.rpow_nonneg hy0.le α
  rw [Real.rpow_natCast, Real.norm_of_nonneg hk, Real.norm_of_nonneg hp] at hy
  have h2 : (|c| + 1) * Real.log y ^ k ≤ y ^ α := by
    have h3 := mul_le_mul_of_nonneg_left hy (show (0:ℝ) ≤ |c| + 1 by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h3
  have hc : c * Real.log y ^ k ≤ |c| * Real.log y ^ k :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hk
  nlinarith

private lemma ev_rpow_le_rpow (β γ : ℝ) (h : β < γ) (K : ℝ) :
    ∀ᶠ y : ℝ in atTop, K * y ^ β ≤ y ^ γ := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop (max K 0),
    eventually_gt_atTop 0] with y h1 h0
  have e : y ^ γ = y ^ β * y ^ (γ - β) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have hb : 0 ≤ y ^ β := Real.rpow_nonneg h0.le β
  rw [e]
  calc K * y ^ β ≤ max K 0 * y ^ β := mul_le_mul_of_nonneg_right (le_max_left _ _) hb
    _ = y ^ β * max K 0 := mul_comm _ _
    _ ≤ y ^ β * y ^ (γ - β) := mul_le_mul_of_nonneg_left h1 hb

private lemma ev_loglog (c : ℝ) : ∀ᶠ y : ℝ in atTop, c * Real.log (Real.log y) ≤ Real.log y := by
  have h := Real.tendsto_log_atTop.eventually
    (Real.isLittleO_log_id_atTop.def (c := 1 / (|c| + 1)) (by positivity))
  filter_upwards [h, (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 0] with y hy hll hl
  have hll' : 0 ≤ Real.log (Real.log y) := hll
  have hy' : ‖Real.log (Real.log y)‖ ≤ 1 / (|c| + 1) * ‖Real.log y‖ := hy
  rw [Real.norm_of_nonneg hll', Real.norm_of_nonneg hl] at hy'
  have h2 : (|c| + 1) * Real.log (Real.log y) ≤ Real.log y := by
    have h3 := mul_le_mul_of_nonneg_left hy' (show (0:ℝ) ≤ |c| + 1 by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h3
  have hc : c * Real.log (Real.log y) ≤ |c| * Real.log (Real.log y) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hll'
  nlinarith

/-- The pool bound: `C ≥ exp(w(ρ' log y − 21 log log y) − 4 log y)`. -/
private lemma pool_C {y W θρ ρ' lx : ℝ} {w C : ℕ} (hy0 : 0 < y) (hly : 1 ≤ Real.log y)
    (hw1 : 1 ≤ w) (hwW : (w : ℝ) ≤ W) (hρ' : y ^ θρ / W = y ^ ρ')
    (hB : 1 * Real.log y ^ 21 ≤ y ^ ρ') (hlx1 : 1 ≤ lx) (hlxy : lx ≤ y ^ 2)
    (hC : ((y ^ θρ / Real.log y ^ 21) / w) ^ w ≤ (C : ℝ) * (lx * Real.log lx)) :
    Real.exp (w * (ρ' * Real.log y - 21 * Real.log (Real.log y)) - 4 * Real.log y) ≤ C := by
  have hl0 : 0 < Real.log y := by linarith
  have hl21 : 0 < Real.log y ^ 21 := pow_pos hl0 21
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw1
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = y ^ ρ' / Real.log y ^ 21 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hBdef, le_div_iff₀ hl21]; linarith
  have hBpos : 0 < B := by linarith
  have hb : B ≤ (y ^ θρ / Real.log y ^ 21) / w := by
    rw [hBdef, ← hρ']
    calc y ^ θρ / W / Real.log y ^ 21 = y ^ θρ / (Real.log y ^ 21 * W) := by
          rw [div_div, mul_comm]
      _ ≤ y ^ θρ / (Real.log y ^ 21 * w) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _) (mul_pos hl21 hwpos)
            (mul_le_mul_of_nonneg_left hwW hl21.le)
      _ = (y ^ θρ / Real.log y ^ 21) / w := (div_div _ _ _).symm
  have hlogB : Real.log B = ρ' * Real.log y - 21 * Real.log (Real.log y) := by
    rw [hBdef, Real.log_div (Real.rpow_pos_of_pos hy0 _).ne' hl21.ne', Real.log_rpow hy0,
      Real.log_pow]
    push_cast; ring
  have hBw : B ^ w = Real.exp (w * Real.log B) := by
    rw [Real.exp_nat_mul, Real.exp_log hBpos]
  have h1 : B ^ w ≤ ((y ^ θρ / Real.log y ^ 21) / w) ^ w := pow_le_pow_left₀ hBpos.le hb w
  have hlogl : Real.log lx ≤ lx := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < lx)]
  have h2 : lx * Real.log lx ≤ y ^ 4 := by
    calc lx * Real.log lx ≤ lx * lx := mul_le_mul_of_nonneg_left hlogl (by linarith)
      _ ≤ y ^ 2 * y ^ 2 := mul_le_mul hlxy hlxy (by linarith) (by positivity)
      _ = y ^ 4 := by ring
  have h4 : Real.exp (4 * Real.log y) = y ^ 4 := by
    rw [show (4 : ℝ) * Real.log y = ((4 : ℕ) : ℝ) * Real.log y by norm_num, Real.exp_nat_mul,
      Real.exp_log hy0]
  rw [Real.exp_sub, h4, div_le_iff₀ (pow_pos hy0 4), ← hlogB, ← hBw]
  calc B ^ w ≤ C * (lx * Real.log lx) := h1.trans hC
    _ ≤ C * y ^ 4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- `w`, `x` and `P`. -/
private lemma setup_wx {y e a : ℝ} {w : ℕ} {t x : ℝ} (hly : 1 ≤ Real.log y)
    (hW2 : 2 ≤ y ^ e) (hW6 : 6 * y ^ e ≤ y) (ha0 : 39 / 200 ≤ a) (ha1 : a ≤ 1 / 5)
    (hw : w = ⌊y ^ e⌋₊) (ht : t = y ^ w) (hx : x = t ^ (1 / a)) :
    1 ≤ w ∧ (w : ℝ) ≤ y ^ e ∧ y ^ e / 2 ≤ w ∧ 1 ≤ x ∧ Real.log x = w * Real.log y / a ∧
      1 ≤ Real.log x ∧ Real.log x ≤ 200 / 39 * (w * Real.log y) ∧ Real.log x ≤ y ^ 2 ∧
      2 ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧
      Real.log ((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log 2 + w * Real.log y + Real.log x ∧
      w * Real.log y ≤ Real.log x := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hly0 : (0 : ℝ) < Real.log y := by linarith
  have ha : 0 < a := by linarith
  have hwW : (w : ℝ) ≤ y ^ e := by rw [hw]; exact Nat.floor_le (Real.rpow_nonneg hy0.le _)
  have hwW' : y ^ e < w + 1 := by rw [hw]; exact Nat.lt_floor_add_one _
  have hw1r : (1 : ℝ) ≤ w := by linarith
  have hwly1 : 1 ≤ (w : ℝ) * Real.log y := one_le_mul_of_one_le_of_one_le hw1r hly
  have hwly : (w : ℝ) * Real.log y ≤ y ^ e * Real.log y := mul_le_mul_of_nonneg_right hwW hly0.le
  have hyw : (0 : ℝ) < y ^ w := pow_pos hy0 w
  have hlx : Real.log x = w * Real.log y / a := by
    rw [hx, ht, Real.log_rpow hyw, Real.log_pow]; ring
  have hx1 : 1 ≤ x := by
    rw [hx, ht]; exact Real.one_le_rpow (one_le_pow₀ (by linarith)) (one_div_pos.mpr ha).le
  have hlxle : Real.log x ≤ 200 / 39 * (w * Real.log y) := by
    rw [hlx, div_le_iff₀ ha]
    have : 0 ≤ (w : ℝ) * Real.log y := by linarith
    linarith [mul_le_mul_of_nonneg_left ha0 this]
  have hlx1 : 1 ≤ Real.log x := by rw [hlx, le_div_iff₀ ha]; linarith
  have hly_le : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy0]
  have h6 : 6 * y ^ e * Real.log y ≤ y * Real.log y := mul_le_mul_of_nonneg_right hW6 hly0.le
  have h7 : y * Real.log y ≤ y ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hly_le hy0.le
  have hfy : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr (by linarith)
  have hfx : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx1
  have hm : 1 ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ := by simpa using Nat.mul_le_mul (Nat.one_le_pow w _ hfy) hfx
  have hmr : ((⌊y⌋₊ ^ w * ⌊x⌋₊ : ℕ) : ℝ) ≤ y ^ w * x := by
    push_cast
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hy0.le) w)
      (Nat.floor_le (by linarith)) (Nat.cast_nonneg _) hyw.le
  have hm1 : (1 : ℝ) ≤ ((⌊y⌋₊ ^ w * ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hm
  have hP : ((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (y ^ w * x) := by
    push_cast at hmr hm1 ⊢; linarith
  have hPpos : (0 : ℝ) < ((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
  refine ⟨by exact_mod_cast hw1r, hwW, by linarith, hx1, hlx, hlx1, hlxle, by linarith,
    Nat.succ_le_succ hm, ?_, ?_⟩
  · calc _ ≤ Real.log (2 * (y ^ w * x)) := Real.log_le_log hPpos hP
      _ = _ := by
        rw [Real.log_mul (by norm_num) (mul_pos hyw (by linarith)).ne',
          Real.log_mul hyw.ne' (by linarith), Real.log_pow]; ring
  · rw [hlx, le_div_iff₀ ha]
    have : 0 ≤ (w : ℝ) * Real.log y := by linarith
    linarith [mul_le_mul_of_nonneg_left ha1 this]

/-- `λ > 0`, `log λ ≥ K log y` and `λ^n ≤ exp(n(log 2 + 30 y^θ log y))`. -/
private lemma lam_facts {y eθ K : ℝ} {lam : ℕ} (hly : 1 ≤ Real.log y) (hK : 0 < K)
    (hθl : 7 * K * Real.log y ^ 21 ≤ y ^ eθ)
    (hlo : y ^ eθ / (7 * Real.log y ^ 20) ≤ Real.log lam)
    (hup : Real.log lam ≤ Real.log 2 + 30 * y ^ eθ * Real.log y) :
    0 < (lam : ℝ) ∧ K * Real.log y ≤ Real.log lam ∧
      ∀ n : ℕ, (lam : ℝ) ^ n ≤ Real.exp (n * (Real.log 2 + 30 * y ^ eθ * Real.log y)) := by
  have hly0 : (0 : ℝ) < Real.log y := by linarith
  have hl20 : 0 < Real.log y ^ 20 := pow_pos hly0 20
  have hlam_lo : K * Real.log y ≤ Real.log lam := by
    refine le_trans ?_ hlo
    rw [le_div_iff₀ (mul_pos (by norm_num) hl20)]
    have : K * Real.log y * (7 * Real.log y ^ 20) = 7 * K * Real.log y ^ 21 := by ring
    linarith
  have hlam0 : (0 : ℝ) < lam := by
    rcases Nat.eq_zero_or_pos lam with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hlam_lo; nlinarith
    · exact_mod_cast h
  refine ⟨hlam0, hlam_lo, fun n => ?_⟩
  rw [Real.exp_nat_mul]
  refine pow_le_pow_left₀ hlam0.le ?_ n
  rw [← Real.exp_log hlam0]; exact Real.exp_le_exp.mpr hup

private lemma ev_U_le (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    ∀ᶠ y : ℝ in atTop, Real.log 2 + 30 * y ^ θ * Real.log y ≤ y := by
  filter_upwards [ev_logpow_le (1 - θ) (by linarith) 1 31, eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop h0).eventually_ge_atTop 1] with y h hy0 hly hθ
  have e : y ^ θ * y ^ (1 - θ) = y := by rw [← Real.rpow_add hy0]; norm_num
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [pow_one] at h
  have h2 := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hy0.le θ)
  rw [e] at h2
  have h3 : 1 ≤ y ^ θ * Real.log y := one_le_mul_of_one_le_of_one_le hθ hly
  linarith

private lemma ev_facts (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (H ℓ₀ : ℕ) :
    ∀ᶠ y : ℝ in atTop, 2 ≤ y ∧ 800 ≤ Real.log y ∧ 4 ≤ Real.log (Real.log y) ∧
      2 ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
      6 * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ≤ y ∧
      1 * Real.log y ^ 21 ≤ y ^ ((1 / 18 - 3 * ι) * (1 - ι)) ∧
      840 * Real.log (Real.log y) ≤ Real.log y ∧
      96000 * y ^ (1 / 6 - 2 * ι) ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
      160 * (24 + Real.log (800 * ((H : ℝ) + 1))) ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
      7 * 9 * Real.log y ^ 21 ≤ y ^ (1 / 6 - 2 * ι) ∧
      Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y ≤ y ∧
      (ℓ₀ : ℝ) ≤ y ∧ 1600 * (H : ℝ) * ℓ₀ ≤ y ∧ 1 / ι ≤ y ∧ 1000 ≤ y := by
  have hθ' : 0 < 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) := by nlinarith
  have hθ'1 : 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) < 1 := by nlinarith
  have hρ' : 0 < (1 / 18 - 3 * ι) * (1 - ι) := mul_pos (by linarith) (by linarith)
  have hθ : 0 < 1 / 6 - 2 * ι := by linarith
  have hθ1 : 1 / 6 - 2 * ι < 1 := by linarith
  have hlt : 1 / 6 - 2 * ι < 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) := by
    nlinarith [mul_pos hι (by linarith : (0:ℝ) < 1 / 18 - 3 * ι)]
  have e6 := ev_rpow_le_rpow _ 1 hθ'1 6
  simp only [Real.rpow_one] at e6
  filter_upwards [eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 800,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 4,
    (tendsto_rpow_atTop hθ').eventually_ge_atTop 2, e6, ev_logpow_le _ hρ' 21 1, ev_loglog 840,
    ev_rpow_le_rpow _ _ hlt 96000,
    (tendsto_rpow_atTop hθ').eventually_ge_atTop (160 * (24 + Real.log (800 * ((H : ℝ) + 1)))),
    ev_logpow_le _ hθ 21 (7 * 9), ev_U_le _ hθ hθ1, eventually_ge_atTop (ℓ₀ : ℝ),
    eventually_ge_atTop (1600 * (H : ℝ) * ℓ₀), eventually_ge_atTop (1 / ι),
    eventually_ge_atTop 1000] with y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- `C ≥ 800 (H+1) e^{20(log 2 + 30 y^θ log y)}`. -/
private lemma pool_big {y eθ e eρ r lx : ℝ} {w C H : ℕ} (hy0 : 0 < y) (hly : 1 ≤ Real.log y)
    (hw1 : 1 ≤ w) (hwW : (w : ℝ) ≤ y ^ e) (hwW2 : y ^ e / 2 ≤ w)
    (hρeq : y ^ eρ / y ^ e = y ^ r) (hr : 1 / 20 ≤ r)
    (hB : 1 * Real.log y ^ 21 ≤ y ^ r) (hll : 840 * Real.log (Real.log y) ≤ Real.log y)
    (hWθ : 96000 * y ^ eθ ≤ y ^ e) (hWH : 160 * (24 + Real.log (800 * ((H : ℝ) + 1))) ≤ y ^ e)
    (hlx1 : 1 ≤ lx) (hlxy : lx ≤ y ^ 2)
    (hC : ((y ^ eρ / Real.log y ^ 21) / w) ^ w ≤ (C : ℝ) * (lx * Real.log lx)) :
    800 * ((H : ℝ) + 1) * Real.exp (20 * (Real.log 2 + 30 * y ^ eθ * Real.log y)) ≤ C := by
  have hly0 : (0 : ℝ) < Real.log y := by linarith
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hCl := pool_C hy0 hly hw1 hwW hρeq hB hlx1 hlxy hC
  have hq1 : Real.log y / 40 ≤ r * Real.log y - 21 * Real.log (Real.log y) := by
    linarith [mul_le_mul_of_nonneg_right hr hly0.le]
  have hq3 := mul_le_mul hwW2 hq1 (div_nonneg hly0.le (by norm_num)) (Nat.cast_nonneg w)
  have hq4 := mul_le_mul_of_nonneg_right hWθ hly0.le
  have hq5 := mul_le_mul_of_nonneg_right hWH hly0.le
  have hH0 : 0 ≤ Real.log (800 * ((H : ℝ) + 1)) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)])
  have hq6 : Real.log (800 * ((H : ℝ) + 1)) ≤ Real.log (800 * ((H : ℝ) + 1)) * Real.log y :=
    le_mul_of_one_le_right hH0 hly
  have hQ : Real.log (800 * ((H : ℝ) + 1)) + 20 * (Real.log 2 + 30 * y ^ eθ * Real.log y) ≤
      w * (r * Real.log y - 21 * Real.log (Real.log y)) - 4 * Real.log y := by
    linarith
  have hX := (Real.exp_le_exp.mpr hQ).trans hCl
  rwa [Real.exp_add, Real.exp_log (show (0:ℝ) < 800 * ((H : ℝ) + 1) by positivity)] at hX

/-- The conjuncts that use only the size of `C`. -/
private lemma conjC {H lam Cc Ac : ℕ} (hlam1 : (1:ℝ) ≤ lam)
    (hC1 : 800 * ((H:ℝ) + 1) * (lam : ℝ) ^ 20 ≤ Cc) (hA : Ac ≤ H * lam ^ 10) (hAC : Ac ≤ Cc) :
    400 ≤ Cc ∧ (4 : ℝ) ≤ ((Cc - Ac : ℕ) : ℝ) ∧ ((Cc - Ac : ℕ) : ℝ) ≤ Cc ∧
      (Ac : ℝ) * ((lam ^ 10 : ℕ) : ℝ) / Cc ≤ 1 / 4 := by
  have hl10 : (1:ℝ) ≤ (lam:ℝ) ^ 10 := one_le_pow₀ hlam1
  have hl20 : (lam:ℝ) ^ 10 ≤ (lam:ℝ) ^ 20 := pow_le_pow_right₀ hlam1 (by norm_num)
  have hl20' : (1:ℝ) ≤ (lam:ℝ) ^ 20 := one_le_pow₀ hlam1
  have hH : (0:ℝ) ≤ H := Nat.cast_nonneg H
  have hHl : (0:ℝ) ≤ H * (lam:ℝ) ^ 20 := mul_nonneg hH (by linarith)
  have hAr : (Ac : ℝ) ≤ H * (lam:ℝ) ^ 10 := by exact_mod_cast hA
  have hCr : (800:ℝ) ≤ Cc := by linarith
  have hCpos : (0:ℝ) < Cc := by linarith
  refine ⟨by exact_mod_cast (by linarith : (400:ℝ) ≤ Cc), ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hAC]; linarith [mul_le_mul_of_nonneg_left hl20 hH]
  · exact_mod_cast Nat.sub_le Cc Ac
  · rw [Nat.cast_pow, div_le_iff₀ hCpos]
    have h1 := mul_le_mul_of_nonneg_right hAr (by linarith : (0:ℝ) ≤ (lam:ℝ) ^ 10)
    have h2 : (H : ℝ) * (lam:ℝ) ^ 10 * (lam:ℝ) ^ 10 = H * (lam:ℝ) ^ 20 := by ring
    linarith

/-- `(1/2 + ι) J ≤ N/2` and `J ≤ N/2` when `J ≤ N^ι`, `N ≥ 4`. -/
private lemma half_bound {N J ι : ℝ} (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (hN : 4 ≤ N) (hJ : J ≤ N ^ ι) :
    (1 / 2 + ι) * J ≤ N / 2 ∧ J ≤ N / 2 := by
  have hN1 : 1 ≤ N := by linarith
  have h1 : N ^ ι ≤ N ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hs : N ^ (1 / 2 : ℝ) = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  have h2 : 2 ≤ Real.sqrt N := by rw [Real.le_sqrt' (by norm_num)]; linarith
  have hJs : J ≤ Real.sqrt N := hJ.trans (h1.trans hs.le)
  have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  constructor
  · have a1 := mul_le_mul_of_nonneg_left hJs (by linarith : (0:ℝ) ≤ 1 / 2 + ι)
    have a2 := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 + ι ≤ Real.sqrt N / 2) hs0
    nlinarith
  · have a2 := mul_le_mul_of_nonneg_left h2 hs0
    nlinarith

/-- `1 ≤ log x`, `1 ≤ log x (log log x)³`, `400/log x + (log log x)^{-1/2} ≤ 1`. -/
private lemma conj_lx {ly lx : ℝ} (hly : 800 ≤ ly) (hll4 : 4 ≤ Real.log ly) (hlylx : ly ≤ lx) :
    1 ≤ lx ∧ 1 ≤ lx * Real.log lx ^ 3 ∧
      ((400 : ℕ) : ℝ) / lx + (Real.sqrt (Real.log lx))⁻¹ ≤ 1 ∧ 0 ≤ Real.log lx := by
  have hlx : 800 ≤ lx := by linarith
  have h4 : 4 ≤ Real.log lx := le_trans hll4 (Real.log_le_log (by linarith) hlylx)
  have hs : 2 ≤ Real.sqrt (Real.log lx) := by rw [Real.le_sqrt' (by norm_num)]; linarith
  have hinv : (Real.sqrt (Real.log lx))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hs
  have hd : (400 : ℝ) / lx ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨by linarith, one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith)),
    ?_, by linarith⟩
  rw [Nat.cast_ofNat]; linarith

/-- `log(L k ℓ₀) ≤ 3 y²`. -/
private lemma logLkl {y x : ℝ} {L k ℓ₀ : ℕ} (hy1 : 1 ≤ y) (hL : Real.log (L : ℝ) ≤ y) (hL1 : 1 ≤ L)
    (hk : 0 < k) (hkx : (k : ℝ) ≤ x) (hlxy : Real.log x ≤ y ^ 2) (hℓ₀ : 0 < ℓ₀)
    (hℓy : (ℓ₀ : ℝ) ≤ y) :
    0 < ((L * k * ℓ₀ : ℕ) : ℝ) ∧ Real.log ((L * k * ℓ₀ : ℕ) : ℝ) ≤ 3 * y ^ 2 := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL1
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hl0 : (0:ℝ) < ℓ₀ := by exact_mod_cast hℓ₀
  rw [Nat.cast_mul, Nat.cast_mul]
  refine ⟨mul_pos (mul_pos hL0 hk0) hl0, ?_⟩
  rw [Real.log_mul (mul_pos hL0 hk0).ne' hl0.ne', Real.log_mul hL0.ne' hk0.ne']
  have h1 : Real.log k ≤ Real.log x := Real.log_le_log hk0 hkx
  have h2 : Real.log ℓ₀ ≤ ℓ₀ := by linarith [Real.log_le_sub_one_of_pos hl0]
  have h3 : y ≤ y ^ 2 := by nlinarith
  linarith

/-- The two conjuncts `λ H ℓ₀ (2 + G) ≤ λ²` and `1600 λ H ℓ₀ log x (log log x)³ ≤ λ²`. -/
private lemma conj67 {l y G lx H ℓ : ℝ} (hy1 : 1 ≤ y) (hl : y ^ 9 ≤ l) (hH : 0 ≤ H) (hℓ : 0 ≤ ℓ)
    (hHℓ : 1600 * H * ℓ ≤ y) (hG : G ≤ 3 * y ^ 2) (hlx1 : 1 ≤ lx) (hlxy : lx ≤ y ^ 2)
    (hlog : 0 ≤ Real.log lx) :
    l * H * ℓ * (2 + G) ≤ l ^ 2 ∧ 4 * 400 * (l * H * ℓ) * (lx * Real.log lx ^ 3) ≤ l ^ 2 := by
  have hy9 : y ≤ y ^ 9 := le_self_pow₀ hy1 (by norm_num)
  have hl0 : 0 ≤ l := by linarith
  have hHℓ0 : 0 ≤ H * ℓ := mul_nonneg hH hℓ
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
  have hy3 : y ^ 3 ≤ y ^ 9 := pow_le_pow_right₀ hy1 (by norm_num)
  constructor
  · have h1 : H * ℓ * (2 + G) ≤ H * ℓ * (5 * y ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hHℓ0
    have h2 : 5 * (H * ℓ) * y ^ 2 ≤ y * y ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : H * ℓ * (2 + G) ≤ l := by linarith
    have := mul_le_mul_of_nonneg_left h3 hl0
    linarith
  · have hll : Real.log lx ≤ lx := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < lx)]
    have h1 : Real.log lx ^ 3 ≤ lx ^ 3 := pow_le_pow_left₀ hlog hll 3
    have h2 : lx * Real.log lx ^ 3 ≤ lx * lx ^ 3 := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : lx ^ 4 ≤ (y ^ 2) ^ 4 := pow_le_pow_left₀ (by linarith) hlxy 4
    have h4 : lx * Real.log lx ^ 3 ≤ y ^ 8 := by linarith
    have h5 : 1600 * (H * ℓ) * (lx * Real.log lx ^ 3) ≤ 1600 * (H * ℓ) * y ^ 8 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 1600 * H * ℓ * y ^ 8 ≤ y * y ^ 8 :=
      mul_le_mul_of_nonneg_right hHℓ (by positivity)
    have h7 : 1600 * (H * ℓ) * (lx * Real.log lx ^ 3) ≤ l := by linarith
    have := mul_le_mul_of_nonneg_left h7 hl0
    linarith

/-- `cos(1/(2l²))^m ≤ exp(−m/(16 l⁴))`. -/
private lemma cos_pow_le (l : ℝ) (hl : 1 ≤ l) (m : ℕ) :
    Real.cos (1 / (2 * l ^ 2)) ^ m ≤ Real.exp (-(m / (16 * l ^ 4))) := by
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have hden : 0 < 2 * l ^ 2 := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (2 * l ^ 2) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 < u := by rw [hu]; exact div_pos one_pos hden
  have hu1 : u ≤ 1 / 2 := by rw [hu, div_le_div_iff₀ hden two_pos]; linarith
  have habs : |u| ≤ 1 := by rw [abs_of_pos hu0]; linarith
  have hb := Real.cos_bound habs
  rw [abs_of_pos hu0] at hb
  have hb' := abs_le.mp hb
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hu24 := mul_nonneg (sq_nonneg u) (by linarith : (0:ℝ) ≤ 1 / 4 - u ^ 2)
  have hu40 : 0 ≤ u ^ 4 := pow_nonneg hu0.le 4
  have hu4 : u ^ 4 ≤ 1 / 16 := by nlinarith
  have hcos_le : Real.cos u ≤ 1 - u ^ 2 / 4 := by linarith [hb'.2]
  have hcos0 : 0 ≤ Real.cos u := by linarith [hb'.1]
  have hexp : Real.cos u ≤ Real.exp (-(u ^ 2 / 4)) := by
    have := Real.add_one_le_exp (-(u ^ 2 / 4)); linarith
  have hu2eq : u ^ 2 = 1 / (4 * l ^ 4) := by rw [hu]; ring
  calc Real.cos u ^ m ≤ Real.exp (-(u ^ 2 / 4)) ^ m := pow_le_pow_left₀ hcos0 hexp m
    _ = Real.exp (m * (-(u ^ 2 / 4))) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp (-(m / (16 * l ^ 4))) := by rw [hu2eq]; congr 1; ring

/-- The conjunct with the binomial coefficient. -/
private lemma part10 {lam : ℕ} {D Y Lk : ℝ} (hY : 1 ≤ Y) (hD1 : 1 ≤ D) (hDY : D ≤ Y ^ 2)
    (hlam : 640 * Y ^ 3 ≤ (lam : ℝ)) (hloglam : Real.log lam ≤ Y)
    (hLk0 : 0 < Lk) (hLk : Real.log Lk ≤ 3 * Y ^ 2) (hm : 16 * lam ^ 9 ≤ lam ^ 10) :
    Lk * ((lam ^ 10).choose (16 * lam ^ 9) : ℝ) * (1 - 1 / D) ^ (lam ^ 10 - 16 * lam ^ 9) ≤
      1 / 4 := by
  have hY3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
  have hl1 : (1:ℝ) ≤ lam := by linarith
  have hl0 : (0:ℝ) < lam := by linarith
  have hch : ((lam ^ 10).choose (16 * lam ^ 9) : ℝ) ≤
      Real.exp (16 * (lam : ℝ) ^ 9 * (10 * Real.log lam)) := by
    have h1 : ((lam ^ 10).choose (16 * lam ^ 9) : ℝ) ≤ ((lam : ℝ) ^ 10) ^ (16 * lam ^ 9) := by
      exact_mod_cast Nat.choose_le_pow _ _
    refine h1.trans (le_of_eq ?_)
    rw [← Real.exp_log (pow_pos hl0 10), ← Real.exp_nat_mul, Real.log_pow]
    congr 1; push_cast; try ring
  have hM : ((lam ^ 10 - 16 * lam ^ 9 : ℕ) : ℝ) = (lam:ℝ) ^ 10 - 16 * (lam:ℝ) ^ 9 := by
    simp [Nat.cast_sub hm]
  have hD0 : 0 < D := by linarith
  have hq0 : 0 ≤ 1 - 1 / D := by
    have : 1 / D ≤ 1 := by rw [div_le_one hD0]; exact hD1
    linarith
  have hq : (1 - 1 / D) ^ (lam ^ 10 - 16 * lam ^ 9) ≤
      Real.exp (-(((lam:ℝ) ^ 10 - 16 * (lam:ℝ) ^ 9) / D)) := by
    calc (1 - 1 / D) ^ (lam ^ 10 - 16 * lam ^ 9)
        ≤ Real.exp (-(1 / D)) ^ (lam ^ 10 - 16 * lam ^ 9) :=
          pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-(1 / D))]) _
      _ = Real.exp (((lam ^ 10 - 16 * lam ^ 9 : ℕ) : ℝ) * (-(1 / D))) :=
          (Real.exp_nat_mul _ _).symm
      _ = _ := by rw [hM]; congr 1; ring
  have hLke : Lk ≤ Real.exp (3 * Y ^ 2) := by
    rw [← Real.exp_log hLk0]; exact Real.exp_le_exp.mpr hLk
  have hlogl0 : 0 ≤ Real.log lam := Real.log_nonneg hl1
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num); linarith
  have hlog40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl9pos : (0:ℝ) ≤ (lam:ℝ) ^ 9 := pow_nonneg hl0.le 9
  have hT : (3 * Y ^ 2 + 160 * (lam:ℝ) ^ 9 * Real.log lam + Real.log 4) * D ≤
      (lam:ℝ) ^ 10 - 16 * (lam:ℝ) ^ 9 := by
    have e1 : 3 * Y ^ 2 + 160 * (lam:ℝ) ^ 9 * Real.log lam + Real.log 4 ≤
        3 * Y ^ 2 + 160 * (lam:ℝ) ^ 9 * Y + 3 := by
      have := mul_le_mul_of_nonneg_left hloglam (by positivity : (0:ℝ) ≤ 160 * (lam:ℝ) ^ 9)
      linarith
    have e0 : 0 ≤ 3 * Y ^ 2 + 160 * (lam:ℝ) ^ 9 * Real.log lam + Real.log 4 := by
      have := mul_nonneg hl9pos hlogl0
      nlinarith [sq_nonneg Y]
    have e2 := mul_le_mul e1 hDY hD0.le
      (by linarith [mul_nonneg hl9pos (by linarith : (0:ℝ) ≤ Y), sq_nonneg Y])
    have e3 : 640 * Y ^ 3 * (lam:ℝ) ^ 9 ≤ (lam:ℝ) ^ 10 := by
      have := mul_le_mul_of_nonneg_right hlam hl9pos
      calc 640 * Y ^ 3 * (lam:ℝ) ^ 9 ≤ (lam:ℝ) * (lam:ℝ) ^ 9 := this
        _ = (lam:ℝ) ^ 10 := by ring
    have hYY : Y ≤ Y ^ 3 := le_self_pow₀ hY (by norm_num)
    have hYl : Y ≤ (lam:ℝ) := by linarith
    have hl9 : (lam:ℝ) ≤ (lam:ℝ) ^ 9 := le_self_pow₀ hl1 (by norm_num)
    have e4 : Y ^ 4 ≤ Y ^ 3 * (lam:ℝ) ^ 9 := by
      calc Y ^ 4 = Y ^ 3 * Y := by ring
        _ ≤ Y ^ 3 * (lam:ℝ) ^ 9 := mul_le_mul_of_nonneg_left (hYl.trans hl9) (by linarith)
    have e5 : Y ^ 2 ≤ Y ^ 4 := pow_le_pow_right₀ hY (by norm_num)
    have e8 : (lam:ℝ) ^ 9 ≤ Y ^ 3 * (lam:ℝ) ^ 9 := le_mul_of_one_le_left hl9pos hY3
    linarith
  have hkey : 3 * Y ^ 2 + 16 * (lam:ℝ) ^ 9 * (10 * Real.log lam) -
      ((lam:ℝ) ^ 10 - 16 * (lam:ℝ) ^ 9) / D ≤ -Real.log 4 := by
    have := (le_div_iff₀ hD0).mpr hT
    linarith
  calc Lk * ((lam ^ 10).choose (16 * lam ^ 9) : ℝ) * (1 - 1 / D) ^ (lam ^ 10 - 16 * lam ^ 9)
      ≤ Real.exp (3 * Y ^ 2) * Real.exp (16 * (lam:ℝ) ^ 9 * (10 * Real.log lam)) *
          Real.exp (-(((lam:ℝ) ^ 10 - 16 * (lam:ℝ) ^ 9) / D)) :=
        mul_le_mul (mul_le_mul hLke hch (Nat.cast_nonneg _) (Real.exp_pos _).le) hq
          (pow_nonneg hq0 _) (by positivity)
    _ = Real.exp (3 * Y ^ 2 + 16 * (lam:ℝ) ^ 9 * (10 * Real.log lam) -
          ((lam:ℝ) ^ 10 - 16 * (lam:ℝ) ^ 9) / D) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; try ring
    _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr hkey
    _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- The conjunct with the three error terms. -/
private lemma part13 {ι y Lk : ℝ} {lam J' : ℕ} (hι : 0 < ι) (hι1 : ι ≤ 1) (hy4 : 4 ≤ y)
    (hyl : y ≤ (lam : ℝ)) (hιl : 1 ≤ ι * lam) (hJ : (lam : ℝ) ^ 20 ≤ J')
    (hJlog : Real.log J' ≤ ι * y) (hLk0 : 0 < Lk) (hLk : Real.log Lk ≤ 3 * y ^ 2) :
    Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' +
        2 * Real.exp (-2 * ι ^ 2 * J') ≤ Lk⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2 := by
  have hl4 : (4:ℝ) ≤ lam := by linarith
  have hl1 : (1:ℝ) ≤ lam := by linarith
  have hl0 : (0:ℝ) < lam := by linarith
  have hJ1 : (1:ℝ) ≤ J' := le_trans (one_le_pow₀ hl1) hJ
  have hJ0 : (0:ℝ) < J' := by linarith
  have h16 : (16:ℝ) ≤ (lam:ℝ) ^ 11 := by
    have := pow_le_pow_left₀ (by norm_num) hl4 11; norm_num at this; linarith
  have t2 : Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' ≤ Real.exp (-(lam : ℝ) ^ 5) := by
    refine (cos_pow_le lam hl1 J').trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff, le_div_iff₀ (mul_pos (by norm_num) (pow_pos hl0 4))]
    linarith [mul_le_mul_of_nonneg_right h16 (pow_nonneg hl0.le 9)]
  have t3 : 2 * Real.exp (-2 * ι ^ 2 * J') ≤ 2 * Real.exp (-(lam : ℝ) ^ 5) := by
    have h1 : 1 ≤ (ι * lam) ^ 2 := one_le_pow₀ hιl
    have h2 : (lam:ℝ) ^ 5 ≤ (lam:ℝ) ^ 18 := pow_le_pow_right₀ hl1 (by norm_num)
    have h3 : (lam:ℝ) ^ 18 ≤ (ι * lam) ^ 2 * (lam:ℝ) ^ 18 :=
      le_mul_of_one_le_left (by positivity) h1
    have h4 : ι ^ 2 * (lam:ℝ) ^ 20 ≤ ι ^ 2 * J' := mul_le_mul_of_nonneg_left hJ (sq_nonneg ι)
    have h5 : (ι * lam) ^ 2 * (lam:ℝ) ^ 18 = ι ^ 2 * (lam:ℝ) ^ 20 := by ring
    have h6 : (0:ℝ) ≤ (lam:ℝ) ^ 5 := by positivity
    have h7 : (0:ℝ) ≤ ι ^ 2 * (J':ℝ) := by positivity
    have : -2 * ι ^ 2 * (J':ℝ) ≤ -(lam:ℝ) ^ 5 := by linarith
    gcongr
  have hRHS : Lk⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2 = (2 * Lk * (J' : ℝ) ^ (lam ^ 2 + 1))⁻¹ := by
    rw [inv_pow]; ring
  have hD0 : 0 < 2 * Lk * (J' : ℝ) ^ (lam ^ 2 + 1) := mul_pos (mul_pos two_pos hLk0) (pow_pos hJ0 _)
  have hJe : (J' : ℝ) ≤ Real.exp (ι * y) := by
    rw [← Real.exp_log hJ0]; exact Real.exp_le_exp.mpr hJlog
  have hJn : (J' : ℝ) ^ (lam ^ 2 + 1) ≤ Real.exp (((lam:ℝ) ^ 2 + 1) * (ι * y)) := by
    calc (J' : ℝ) ^ (lam ^ 2 + 1) ≤ Real.exp (ι * y) ^ (lam ^ 2 + 1) :=
          pow_le_pow_left₀ hJ0.le hJe _
      _ = Real.exp (((lam ^ 2 + 1 : ℕ) : ℝ) * (ι * y)) := (Real.exp_nat_mul _ _).symm
      _ = _ := by norm_num
  have hLke : Lk ≤ Real.exp (3 * y ^ 2) := by
    rw [← Real.exp_log hLk0]; exact Real.exp_le_exp.mpr hLk
  have hkey : 3 * y ^ 2 + ((lam:ℝ) ^ 2 + 1) * (ι * y) + Real.log 8 ≤ (lam:ℝ) ^ 5 := by
    have hlog8 : Real.log 8 ≤ 7 := by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]
    have a1 : ι * y ≤ lam := by
      have := mul_le_mul_of_nonneg_right hι1 (by linarith : (0:ℝ) ≤ y); linarith
    have a2 : ((lam:ℝ) ^ 2 + 1) * (ι * y) ≤ ((lam:ℝ) ^ 2 + 1) * lam :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have a3 : y ^ 2 ≤ (lam:ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hyl 2
    have h16' : (16:ℝ) ≤ (lam:ℝ) ^ 2 := by
      calc (16:ℝ) = 4 * 4 := by norm_num
        _ ≤ lam * lam := mul_le_mul hl4 hl4 (by norm_num) (by linarith)
        _ = (lam:ℝ) ^ 2 := (sq _).symm
    have a4 : (lam:ℝ) ^ 3 * 16 ≤ (lam:ℝ) ^ 3 * (lam:ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h16' (by positivity)
    have a5 : (lam:ℝ) ≤ (lam:ℝ) ^ 3 := le_self_pow₀ hl1 (by norm_num)
    have a6 : (lam:ℝ) ^ 2 ≤ (lam:ℝ) ^ 3 := pow_le_pow_right₀ hl1 (by norm_num)
    have a7 : (1:ℝ) ≤ (lam:ℝ) ^ 3 := one_le_pow₀ hl1
    linarith
  have hsum : Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' +
      2 * Real.exp (-2 * ι ^ 2 * J') ≤ 4 * Real.exp (-(lam : ℝ) ^ 5) := by linarith
  have hD : 2 * Lk * (J' : ℝ) ^ (lam ^ 2 + 1) ≤
      2 * Real.exp (3 * y ^ 2) * Real.exp (((lam:ℝ) ^ 2 + 1) * (ι * y)) := by
    have := mul_le_mul hLke hJn (by positivity) (Real.exp_pos _).le
    linarith
  have hfin : 4 * Real.exp (-(lam:ℝ) ^ 5) *
      (2 * Real.exp (3 * y ^ 2) * Real.exp (((lam:ℝ) ^ 2 + 1) * (ι * y))) ≤ 1 := by
    have e : 4 * Real.exp (-(lam:ℝ) ^ 5) *
        (2 * Real.exp (3 * y ^ 2) * Real.exp (((lam:ℝ) ^ 2 + 1) * (ι * y))) =
        8 * Real.exp (3 * y ^ 2 + ((lam:ℝ) ^ 2 + 1) * (ι * y) + -(lam:ℝ) ^ 5) := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [e]
    calc 8 * Real.exp (3 * y ^ 2 + ((lam:ℝ) ^ 2 + 1) * (ι * y) + -(lam:ℝ) ^ 5)
        ≤ 8 * Real.exp (-Real.log 8) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = 1 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [hRHS, ← one_div, le_div_iff₀ hD0]
  calc (Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' +
        2 * Real.exp (-2 * ι ^ 2 * J')) * (2 * Lk * (J' : ℝ) ^ (lam ^ 2 + 1))
      ≤ (4 * Real.exp (-(lam : ℝ) ^ 5)) * (2 * Lk * (J' : ℝ) ^ (lam ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_right hsum hD0.le
    _ ≤ (4 * Real.exp (-(lam : ℝ) ^ 5)) *
        (2 * Real.exp (3 * y ^ 2) * Real.exp (((lam:ℝ) ^ 2 + 1) * (ι * y))) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ 1 := hfin

end P246fNumpool

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_numpool (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ H n : ℕ) (hℓ₀ : 0 < ℓ₀) (hn : n = 400) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ), w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam L k Cc Ac J' : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
      Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k → (k : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (Cc : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (Cc : ℝ) ≤ y → Ac ≤ H * lam ^ 10 → Ac ≤ Cc →
      lam ^ 20 ≤ J' → (J' : ℝ) ≤ ((Cc - Ac : ℕ) : ℝ) ^ ι →
      1 ≤ Real.log x ∧ 1 ≤ Real.log x * Real.log (Real.log x) ^ 3 ∧ n ≤ Cc ∧ (n : ℝ) / Real.log x + (Real.sqrt (Real.log (Real.log x)))⁻¹ ≤ 1 ∧
      2 ≤ lam ∧ ((lam * H * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * k * ℓ₀ : ℕ) : ℝ)) ≤ (lam : ℝ) ^ 2 ∧
      4 * (n : ℝ) * ((lam * H * ℓ₀ : ℕ) : ℝ) * (Real.log x * Real.log (Real.log x) ^ 3) ≤ (lam : ℝ) ^ 2 ∧
      16 * lam ^ 9 ≤ lam ^ 10 ∧
      Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ (16 * lam ^ 9) ≤ Real.exp (-(lam : ℝ) ^ 5) ∧
      ((L * k * ℓ₀ : ℕ) : ℝ) * ((lam ^ 10).choose (16 * lam ^ 9) : ℝ) *
        (1 - 1 / Real.log x) ^ (lam ^ 10 - 16 * lam ^ 9) ≤ 1 / 4 ∧
      lam ^ 10 ≤ J' ∧ (1 / 2 + ι) * (J' : ℝ) ≤ ((Cc - Ac : ℕ) : ℝ) / 2 ∧
      Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' + 2 * Real.exp (-2 * ι ^ 2 * J') ≤
        ((L * k * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2 ∧
      (Ac : ℝ) * ((lam ^ 10 : ℕ) : ℝ) / Cc ≤ 1 / 4 := by
  subst hn
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp (P246fNumpool.ev_facts ι hι hι' H ℓ₀)
  refine ⟨y₀, fun y hy w t x hw ht hx lam L k Cc Ac J' hlo hup hL hL1 hk hkx hC hCy hA hAC hJ1 hJ2
    => ?_⟩
  obtain ⟨hy2, hly8, hll4, hW2, hW6, hB, hll, hWθ, hWH, hθl, hU, hℓy, hHℓy, hιy, hy1000⟩ :=
    hy₀ y hy
  have hly : 1 ≤ Real.log y := by linarith only [hly8]
  have hy0 : (0 : ℝ) < y := by linarith only [hy2]
  have hy1 : (1 : ℝ) ≤ y := by linarith only [hy2]
  have hly0 : (0 : ℝ) < Real.log y := by linarith only [hly]
  have hr : (1 : ℝ) / 20 ≤ (1 / 18 - 3 * ι) * (1 - ι) := by nlinarith only [hι, hι']
  obtain ⟨hw1, hwW, hwW2, -, -, hlx1, -, hlxy, -, -, hwlx⟩ :=
    P246fNumpool.setup_wx hly hW2 hW6 (by linarith only [hι']) (by linarith only [hι]) hw ht hx
  obtain ⟨hlam0, hlam_lo, hlamn⟩ := P246fNumpool.lam_facts hly (by norm_num : (0:ℝ) < 9)
    (by linarith only [hθl]) hlo hup
  have hlam9 : y ^ 9 ≤ (lam : ℝ) := by
    calc y ^ 9 = Real.exp (((9 : ℕ) : ℝ) * Real.log y) := by
          rw [Real.exp_nat_mul, Real.exp_log hy0]
      _ ≤ Real.exp (Real.log lam) := Real.exp_le_exp.mpr (by push_cast; linarith only [hlam_lo])
      _ = lam := Real.exp_log hlam0
  have hy3 : y ^ 3 ≤ y ^ 9 := pow_le_pow_right₀ hy1 (by norm_num)
  have hyy3 : y ≤ y ^ 3 := le_self_pow₀ hy1 (by norm_num)
  have hyl : y ≤ (lam : ℝ) := by linarith only [hlam9, hy3, hyy3]
  have hlam1 : (1 : ℝ) ≤ lam := by linarith only [hyl, hy1]
  have hloglam : Real.log lam ≤ y := hup.trans hU
  have hρeq : y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) =
      y ^ ((1 / 18 - 3 * ι) * (1 - ι)) := by
    rw [← Real.rpow_sub hy0]; congr 1; ring
  have hCbig := P246fNumpool.pool_big hy0 hly hw1 hwW hwW2 hρeq hr hB hll hWθ hWH hlx1 hlxy hC
  have hlam20 : (lam : ℝ) ^ 20 ≤
      Real.exp (20 * (Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y)) := by
    exact_mod_cast hlamn 20
  have hC1 : 800 * ((H : ℝ) + 1) * (lam : ℝ) ^ 20 ≤ Cc :=
    le_trans (mul_le_mul_of_nonneg_left hlam20 (by positivity)) hCbig
  obtain ⟨c3, hN4, hNC, c14⟩ := P246fNumpool.conjC hlam1 hC1 hA hAC
  -- log x
  have hlylx : Real.log y ≤ Real.log x :=
    le_trans (le_mul_of_one_le_left hly0.le (by exact_mod_cast hw1)) hwlx
  obtain ⟨c1, c2, c4, hloglx⟩ := P246fNumpool.conj_lx hly8 hll4 hlylx
  -- `λ`
  have hlampos : 0 < lam := by exact_mod_cast hlam0
  have hlam16 : 16 ≤ lam := by exact_mod_cast (by linarith only [hyl, hy1000] : (16:ℝ) ≤ lam)
  have c5 : 2 ≤ lam := le_trans (by norm_num) hlam16
  have c8 : 16 * lam ^ 9 ≤ lam ^ 10 := by
    calc 16 * lam ^ 9 ≤ lam * lam ^ 9 := Nat.mul_le_mul_right _ hlam16
      _ = lam ^ 10 := by ring
  have c11 : lam ^ 10 ≤ J' := (Nat.pow_le_pow_right hlampos (by norm_num)).trans hJ1
  have c9 : Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ (16 * lam ^ 9) ≤ Real.exp (-(lam : ℝ) ^ 5) := by
    refine (P246fNumpool.cos_pow_le lam hlam1 (16 * lam ^ 9)).trans (le_of_eq ?_)
    rw [show ((16 * lam ^ 9 : ℕ) : ℝ) = 16 * (lam:ℝ) ^ 4 * (lam:ℝ) ^ 5 by push_cast; ring,
      mul_div_cancel_left₀ _ (mul_pos (by norm_num) (pow_pos hlam0 4)).ne']
  -- `L k ℓ₀`
  have hLy : Real.log (L : ℝ) ≤ y :=
    hL.trans (Real.rpow_le_self_of_one_le hy1 (by linarith only [hι]))
  obtain ⟨hLk0, hLk⟩ := P246fNumpool.logLkl hy1 hLy hL1 hk hkx hlxy hℓ₀ hℓy
  have hH0 : (0:ℝ) ≤ H := Nat.cast_nonneg H
  have hℓ0 : (0:ℝ) ≤ ℓ₀ := Nat.cast_nonneg ℓ₀
  obtain ⟨c6', c7'⟩ := P246fNumpool.conj67 hy1 hlam9 hH0 hℓ0 hHℓy hLk hlx1 hlxy hloglx
  have c6 : ((lam * H * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * k * ℓ₀ : ℕ) : ℝ)) ≤ (lam : ℝ) ^ 2 := by
    exact_mod_cast c6'
  have c7 : 4 * ((400 : ℕ) : ℝ) * ((lam * H * ℓ₀ : ℕ) : ℝ) *
      (Real.log x * Real.log (Real.log x) ^ 3) ≤ (lam : ℝ) ^ 2 := by
    exact_mod_cast c7'
  -- the binomial conjunct
  have hy6 : (640 : ℝ) ≤ y ^ 6 := by
    have := le_self_pow₀ hy1 (show (6:ℕ) ≠ 0 by norm_num); linarith only [this, hy1000]
  have hlam640 : 640 * y ^ 3 ≤ (lam : ℝ) := by
    have e : y ^ 9 = y ^ 6 * y ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right hy6 (by positivity : (0:ℝ) ≤ y ^ 3)
    linarith only [this, e, hlam9]
  have c10 := P246fNumpool.part10 hy1 hlx1 hlxy hlam640 hloglam hLk0 hLk c8
  -- `J'`
  have hJ'1 : (1:ℝ) ≤ J' := by exact_mod_cast le_trans (Nat.one_le_pow _ _ hlampos) hJ1
  have hN0 : (0:ℝ) < ((Cc - Ac : ℕ) : ℝ) := by linarith only [hN4]
  have hJlog : Real.log J' ≤ ι * y := by
    calc Real.log J' ≤ Real.log (((Cc - Ac : ℕ) : ℝ) ^ ι) :=
          Real.log_le_log (by linarith only [hJ'1]) hJ2
      _ = ι * Real.log ((Cc - Ac : ℕ) : ℝ) := Real.log_rpow hN0 ι
      _ ≤ ι * y := mul_le_mul_of_nonneg_left ((Real.log_le_log hN0 hNC).trans hCy) hι.le
  have c12 := (P246fNumpool.half_bound hι hι' hN4 hJ2).1
  have hιl : 1 ≤ ι * lam := by
    have := mul_le_mul_of_nonneg_left (hιy.trans hyl) hι.le
    rwa [mul_one_div_cancel hι.ne'] at this
  have hJr : (lam : ℝ) ^ 20 ≤ J' := by exact_mod_cast hJ1
  have c13 := P246fNumpool.part13 hι (by linarith only [hι']) (by linarith only [hy1000]) hyl hιl
    hJr hJlog hLk0 hLk
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩
