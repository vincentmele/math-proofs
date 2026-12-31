/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_numscale`, Prove2Me theorem c02efbe7-0968-573c-a439-60af8a80fe4b
  https://prove2.me/theorems/c02efbe7-0968-573c-a439-60af8a80fe4b
Submission 05191d65-cf1a-4db2-9d33-1f3588c2d2aa by vincentmele,
  submitted 2026-12-30 05:01 UTC, accepted 2026-12-30 05:03 UTC.
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_numscale`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

/-! The size bounds of the scales. Write `θ = 1/6 − 2ι`, `θ' = θ + ι(1/18 − 3ι)`, `ρ' = (1/18 − 3ι)(1 − ι)`,
`a = 1/5 − 5ι`, so that `y^{θ+ρ}/y^{θ'} = y^{ρ'}`, `ρ' ≥ 1/20` and `39/200 ≤ a ≤ 1/5`. For large `y`:
* `log λ ≥ y^θ/(7 log²⁰ y) ≥ log y / 7`, so `λ¹⁰ ≥ y`;
* `log x = w log y / a`, `P ≤ 2 y^w x`, so `log P ≤ log 2 + (239/39) y^{θ'} log y ≤ 7 y^{θ'} log y`;
* `log λ¹⁰ ≤ 10 log 2 + 300 y^θ log y ≤ 400 y^θ log y`;
* the pool bound `C ≥ ((y^{θ+ρ}/log²¹ y)/w)^w / (log x log log x) ≥ exp(w(ρ' log y − 21 log log y) − 4 log y)`
  (`b ≥ y^{ρ'}/log²¹ y ≥ 1` and `log x log log x ≤ log² x ≤ y⁴`), with `w ≥ y^{θ'}/2`,
  `840 log log y ≤ log y`, `y^{θ'} ≥ 240000 y^θ` and `A ≤ Hλ¹⁰ ≤ H e^{10(log 2 + 30 y^θ log y)}`, gives
  `C − A ≥ exp(y^{θ'} log y / 100)`; and `log (C − A) ≤ log C ≤ y`.
The eventual facts about `y` come from `log^k y = o(y^α)`, `log log y = o(log y)` and `y^α → ∞`. -/

namespace P246fNumscale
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

private lemma ev_facts (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (H : ℕ) :
    ∀ᶠ y : ℝ in atTop, 2 ≤ y ∧ 1 ≤ Real.log y ∧
      2 ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
      6 * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ≤ y ∧
      1 * Real.log y ^ 21 ≤ y ^ ((1 / 18 - 3 * ι) * (1 - ι)) ∧
      840 * Real.log (Real.log y) ≤ Real.log y ∧
      240000 * y ^ (1 / 6 - 2 * ι) ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
      800 * (15 + Real.log ((H : ℝ) + 1)) ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
      1 * Real.log y ^ 21 ≤ y ^ (1 / 6 - 2 * ι) := by
  have hθ' : 0 < 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) := by nlinarith
  have hθ'1 : 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) < 1 := by nlinarith
  have hρ' : 0 < (1 / 18 - 3 * ι) * (1 - ι) := mul_pos (by linarith) (by linarith)
  have hθ : 0 < 1 / 6 - 2 * ι := by linarith
  have hlt : 1 / 6 - 2 * ι < 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) := by
    nlinarith [mul_pos hι (by linarith : (0:ℝ) < 1 / 18 - 3 * ι)]
  have e6 := ev_rpow_le_rpow _ 1 hθ'1 6
  simp only [Real.rpow_one] at e6
  filter_upwards [eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop hθ').eventually_ge_atTop 2, e6, ev_logpow_le _ hρ' 21 1, ev_loglog 840,
    ev_rpow_le_rpow _ _ hlt 240000,
    (tendsto_rpow_atTop hθ').eventually_ge_atTop (800 * (15 + Real.log ((H : ℝ) + 1))),
    ev_logpow_le _ hθ 21 1] with y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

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
      Real.log ((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log 2 + w * Real.log y + Real.log x := by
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
    Nat.succ_le_succ hm, ?_⟩
  calc _ ≤ Real.log (2 * (y ^ w * x)) := Real.log_le_log hPpos hP
    _ = _ := by
      rw [Real.log_mul (by norm_num) (mul_pos hyw (by linarith)).ne',
        Real.log_mul hyw.ne' (by linarith), Real.log_pow]; ring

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

/-- `C − A ≥ exp(y^{θ'} log y/100)` for one pool. -/
private lemma pool_N {y eθ e eρ r lx : ℝ} {w C A lam H : ℕ} (hy0 : 0 < y) (hly : 1 ≤ Real.log y)
    (hw1 : 1 ≤ w) (hwW : (w : ℝ) ≤ y ^ e) (hwW2 : y ^ e / 2 ≤ w)
    (hρeq : y ^ eρ / y ^ e = y ^ r) (hr : 1 / 20 ≤ r)
    (hB : 1 * Real.log y ^ 21 ≤ y ^ r) (hll : 840 * Real.log (Real.log y) ≤ Real.log y)
    (hWθ : 240000 * y ^ eθ ≤ y ^ e) (hWH : 800 * (15 + Real.log ((H : ℝ) + 1)) ≤ y ^ e)
    (hθ1 : 1 ≤ y ^ eθ) (hlx1 : 1 ≤ lx) (hlxy : lx ≤ y ^ 2)
    (hlam10 : (lam : ℝ) ^ 10 ≤ Real.exp (10 * (Real.log 2 + 30 * y ^ eθ * Real.log y)))
    (hC : ((y ^ eρ / Real.log y ^ 21) / w) ^ w ≤ (C : ℝ) * (lx * Real.log lx))
    (hA : A ≤ H * lam ^ 10) (hAC : A ≤ C) :
    Real.exp (y ^ e * Real.log y / 100) ≤ ((C - A : ℕ) : ℝ) := by
  have hly0 : (0 : ℝ) < Real.log y := by linarith
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hCl := pool_C hy0 hly hw1 hwW hρeq hB hlx1 hlxy hC
  have hq1 : Real.log y / 40 ≤ r * Real.log y - 21 * Real.log (Real.log y) := by
    linarith [mul_le_mul_of_nonneg_right hr hly0.le]
  have hq3 := mul_le_mul hwW2 hq1 (div_nonneg hly0.le (by norm_num)) (Nat.cast_nonneg w)
  have hq4 := mul_le_mul_of_nonneg_right hWθ hly0.le
  have hq5 := mul_le_mul_of_nonneg_right hWH hly0.le
  have hH0 : 0 ≤ Real.log ((H : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)])
  have hq6 : Real.log ((H : ℝ) + 1) ≤ Real.log ((H : ℝ) + 1) * Real.log y :=
    le_mul_of_one_le_right hH0 hly
  have hQ : Real.log ((H : ℝ) + 1) + 10 * (Real.log 2 + 30 * y ^ eθ * Real.log y) +
      y ^ e * Real.log y / 100 + Real.log 2 ≤
      w * (r * Real.log y - 21 * Real.log (Real.log y)) - 4 * Real.log y := by
    linarith
  have hX := (Real.exp_le_exp.mpr hQ).trans hCl
  rw [Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_log (show (0:ℝ) < (H : ℝ) + 1 by positivity),
    Real.exp_log (show (0:ℝ) < 2 by norm_num)] at hX
  have hAr : (A : ℝ) ≤ H * Real.exp (10 * (Real.log 2 + 30 * y ^ eθ * Real.log y)) := by
    have : (A : ℝ) ≤ (H : ℝ) * (lam : ℝ) ^ 10 := by exact_mod_cast hA
    exact this.trans (mul_le_mul_of_nonneg_left hlam10 (Nat.cast_nonneg _))
  have hE1 : 1 ≤ Real.exp (10 * (Real.log 2 + 30 * y ^ eθ * Real.log y)) :=
    Real.one_le_exp (by
      have := mul_nonneg (zero_le_one.trans hθ1) hly0.le
      have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
      linarith)
  have hE2 : 1 ≤ Real.exp (y ^ e * Real.log y / 100) :=
    Real.one_le_exp (by
      have := mul_nonneg (by linarith : (0:ℝ) ≤ y ^ e) hly0.le
      linarith)
  rw [Nat.cast_sub hAC]
  linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg H : (0:ℝ) ≤ H) (by linarith : (0:ℝ) ≤
    Real.exp (10 * (Real.log 2 + 30 * y ^ eθ * Real.log y))))
    (by linarith : (0:ℝ) ≤ 2 * Real.exp (y ^ e * Real.log y / 100) - 1),
    mul_le_mul_of_nonneg_right hE1 (by linarith : (0:ℝ) ≤ Real.exp (y ^ e * Real.log y / 100))]

end P246fNumscale

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_numscale (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (H : ℕ) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ), w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam L k₁ k₂ C₁ C₂ A₁ A₂ : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
      Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k₁ → (k₁ : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₁ : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (C₁ : ℝ) ≤ y → A₁ ≤ H * lam ^ 10 → A₁ ≤ C₁ →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k₂ → (k₂ : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₂ : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (C₂ : ℝ) ≤ y → A₂ ≤ H * lam ^ 10 → A₂ ≤ C₂ →
      y ≤ ((lam ^ 10 : ℕ) : ℝ) ∧ 2 ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧
      Real.log ((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 7 * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y ∧
      Real.log ((lam ^ 10 : ℕ) : ℝ) ≤ 400 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
      y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y / 100 ≤ Real.log ((min (C₁ - A₁) (C₂ - A₂) : ℕ) : ℝ) ∧
      Real.log ((min (C₁ - A₁) (C₂ - A₂) : ℕ) : ℝ) ≤ y := by
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp (P246fNumscale.ev_facts ι hι hι' H)
  refine ⟨y₀, fun y hy w t x hw ht hx lam L k₁ k₂ C₁ C₂ A₁ A₂ hlo hup _ _ _ _ hC₁ hCy₁ hA₁ hAC₁
    _ _ _ _ hC₂ hCy₂ hA₂ hAC₂ => ?_⟩
  obtain ⟨hy2, hly, hW2, hW6, hB, hll, hWθ, hWH, hθl⟩ := hy₀ y hy
  have hy0 : (0 : ℝ) < y := by linarith only [hy2]
  have hly0 : (0 : ℝ) < Real.log y := by linarith only [hly]
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hr : (1 : ℝ) / 20 ≤ (1 / 18 - 3 * ι) * (1 - ι) := by nlinarith only [hι, hι']
  obtain ⟨hw1, hwW, hwW2, hx1, hlx, hlx1, hlxle, hlxy, hP2, hlogP⟩ :=
    P246fNumscale.setup_wx hly hW2 hW6 (by linarith only [hι']) (by linarith only [hι]) hw ht hx
  obtain ⟨hlam0, hlam_lo, hlamn⟩ := P246fNumscale.lam_facts hly (by norm_num : (0:ℝ) < 1 / 7)
    (by linarith only [hθl]) hlo hup
  have hwly1 : 1 ≤ (w : ℝ) * Real.log y :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hw1) hly
  have hwly : (w : ℝ) * Real.log y ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y :=
    mul_le_mul_of_nonneg_right hwW hly0.le
  have c1 : y ≤ ((lam ^ 10 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, ← Real.log_le_log_iff hy0 (pow_pos hlam0 10), Real.log_pow]
    push_cast; linarith only [hlam_lo, hly0]
  have c3 : Real.log ((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤
      7 * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y := by
    have hl2' : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith only [hlogP, hlxle, hwly, hwly1, hl2']
  have hθ1 : 1 ≤ y ^ (1 / 6 - 2 * ι) := by
    have := one_le_pow₀ (n := 21) hly; linarith only [this, hθl]
  have c4 : Real.log ((lam ^ 10 : ℕ) : ℝ) ≤ 400 * y ^ (1 / 6 - 2 * ι) * Real.log y := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast
    have h2 : 1 ≤ y ^ (1 / 6 - 2 * ι) * Real.log y := one_le_mul_of_one_le_of_one_le hθ1 hly
    linarith only [h2, hup, hl2]
  have hρeq : y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) =
      y ^ ((1 / 18 - 3 * ι) * (1 - ι)) := by
    rw [← Real.rpow_sub hy0]; congr 1; ring
  have p1 := P246fNumscale.pool_N hy0 hly hw1 hwW hwW2 hρeq hr hB hll hWθ hWH hθ1 hlx1 hlxy
    (by exact_mod_cast hlamn 10) hC₁ hA₁ hAC₁
  have p2 := P246fNumscale.pool_N hy0 hly hw1 hwW hwW2 hρeq hr hB hll hWθ hWH hθ1 hlx1 hlxy
    (by exact_mod_cast hlamn 10) hC₂ hA₂ hAC₂
  have hmin : Real.exp (y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y / 100) ≤
      ((min (C₁ - A₁) (C₂ - A₂) : ℕ) : ℝ) := by
    rw [Nat.cast_min]; exact le_min p1 p2
  have hminpos : (0 : ℝ) < ((min (C₁ - A₁) (C₂ - A₂) : ℕ) : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) hmin
  refine ⟨c1, hP2, c3, c4, (Real.le_log_iff_exp_le hminpos).mpr hmin, ?_⟩
  calc Real.log ((min (C₁ - A₁) (C₂ - A₂) : ℕ) : ℝ) ≤ Real.log (C₁ : ℝ) :=
        Real.log_le_log hminpos (Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _)))
    _ ≤ y := hCy₁
