/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_numfinal`, Prove2Me theorem 50070f04-0519-57cc-9870-4149053212e0
  https://prove2.me/theorems/50070f04-0519-57cc-9870-4149053212e0
Submission 2770d229-f1b9-498e-8440-16cfbdef2016 by vincentmele,
  submitted 2026-12-30 05:06 UTC, accepted 2026-12-30 05:09 UTC.
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_numfinal`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

/-! The exponent of the count. Notation as in `p246f_numscale`: `θ = 1/6 − 2ι`, `θ' = θ + ι(1/18 − 3ι)`,
`r = (1/18 − 3ι)(1 − ι) ≥ 1/20`, `a = 1/5 − 5ι`, `c = (6/5 − 5ι)/a = 1 + 1/a`, `V = w log y`, so
`log x = V/a` and `E(1 + 2ι)c = (1 − 2ι)(1 − ι) r`. Put `δ = min(η, E) > 0` and `ε = δ/8`.
For large `y` (depending on `ε`):
* each pool has `N = C − A ≥ C/2 ≥ exp(w(r log y − 21 log log y) − 4 log y − log 2)`, hence
  `N ≥ 4` and `Z := (1 − ι) log N − log 2 ≥ (1 − ι)(1 − 3ε) r V`; also `log N ≤ log C ≤ y`;
* `binom(N, s₀) ≥ ((N + 1 − s₀)/s₀)^{s₀} ≥ (N^{1−ι}/2)^{s₀} ≥ exp((1/2 − ι) J' Z)` (`s₀ ≤ J' ≤ N^ι ≤ N/2`);
* `(L k ℓ₀)⁻¹ J'^{−λ²−1}/2 ≥ exp(−(log 2 + 3y² + (λ²+1) ι y))` (`log J' ≤ ι log N ≤ ι y`);
* the left side is `exp(S log P (E − η))` with `log P ≤ log 2 + cV ≤ (1 + ε)cV` and
  `S = 2Hλ¹⁰ + (1 + 2ι)J' ≤ (1 + ε)(1 + 2ι)J'` (`J' ≥ λ²⁰`, `ελ ≥ 2H`);
* the losses `4 log 2 + 6y² + 2(λ²+1)ιy ≤ 14 λ³ ≤ ε λ²⁰ ≤ ε(1 + 2ι) c V J'`;
* with `Q = (1 + 2ι) c V J'` it remains `(1 + ε)²(E − δ) + ε < (1 − 3ε)E`, true for `ε = δ/8`,
  `δ ≤ E ≤ 1`. -/

namespace P246fNumfinal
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

private lemma ev_facts (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (H ℓ₀ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, 2 ≤ y ∧ 1 ≤ ε * Real.log y ∧
      2 ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
      6 * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ≤ y ∧
      1 * Real.log y ^ 21 ≤ y ^ ((1 / 18 - 3 * ι) * (1 - ι)) ∧
      420 * Real.log (Real.log y) ≤ ε * Real.log y ∧
      30000 * y ^ (1 / 6 - 2 * ι) ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
      100 * (14 + Real.log (2 * (H : ℝ))) ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
      140 ≤ ε * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
      7 * 1 * Real.log y ^ 21 ≤ y ^ (1 / 6 - 2 * ι) ∧ (ℓ₀ : ℝ) ≤ y ∧
      13 + 2 * (H : ℝ) ≤ ε * y := by
  have hθ' : 0 < 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) := by nlinarith
  have hθ'1 : 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) < 1 := by nlinarith
  have hρ' : 0 < (1 / 18 - 3 * ι) * (1 - ι) := mul_pos (by linarith) (by linarith)
  have hθ : 0 < 1 / 6 - 2 * ι := by linarith
  have hlt : 1 / 6 - 2 * ι < 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) := by
    nlinarith [mul_pos hι (by linarith : (0:ℝ) < 1 / 18 - 3 * ι)]
  have e6 := ev_rpow_le_rpow _ 1 hθ'1 6
  simp only [Real.rpow_one] at e6
  filter_upwards [eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop (1 / ε),
    (tendsto_rpow_atTop hθ').eventually_ge_atTop 2, e6, ev_logpow_le _ hρ' 21 1,
    ev_loglog (420 / ε), ev_rpow_le_rpow _ _ hlt 30000,
    (tendsto_rpow_atTop hθ').eventually_ge_atTop (100 * (14 + Real.log (2 * (H : ℝ)))),
    (tendsto_rpow_atTop hθ').eventually_ge_atTop (140 / ε),
    ev_logpow_le _ hθ 21 (7 * 1), eventually_ge_atTop (ℓ₀ : ℝ),
    eventually_ge_atTop ((13 + 2 * (H : ℝ)) / ε)] with y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨h1, ?_, h3, h4, h5, ?_, h7, h8, ?_, h10, h11, ?_⟩
  · rw [div_le_iff₀ hε] at h2; linarith
  · have := mul_le_mul_of_nonneg_left h6 hε.le
    have e : ε * (420 / ε * Real.log (Real.log y)) = 420 * Real.log (Real.log y) := by
      rw [← mul_assoc, mul_comm ε, div_mul_cancel₀ _ hε.ne']
    linarith
  · rw [div_le_iff₀ hε] at h9; linarith
  · rw [div_le_iff₀ hε] at h12; linarith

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

/-- One pool: `N = C − A ≥ 4`, `log N ≤ y` and `(1 − ι) log N − log 2 ≥ (1 − ι)(1 − 3ε) r w log y`. -/
private lemma pool_Z {ι ε r y eθ e eρ lx : ℝ} {w C A lam H : ℕ} (hι : 0 < ι) (hι' : ι ≤ 1 / 1000)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8) (hy0 : 0 < y) (hly : 1 ≤ Real.log y) (hH : 1 ≤ H)
    (hw1 : 1 ≤ w) (hwW : (w : ℝ) ≤ y ^ e) (hwW2 : y ^ e / 2 ≤ w)
    (hρeq : y ^ eρ / y ^ e = y ^ r) (hr : 1 / 20 ≤ r)
    (hB : 1 * Real.log y ^ 21 ≤ y ^ r) (hll : 420 * Real.log (Real.log y) ≤ ε * Real.log y)
    (hWθ : 30000 * y ^ eθ ≤ y ^ e) (hWH : 100 * (14 + Real.log (2 * (H : ℝ))) ≤ y ^ e)
    (hεW : 140 ≤ ε * y ^ e) (hlx1 : 1 ≤ lx) (hlxy : lx ≤ y ^ 2)
    (hlam10 : (lam : ℝ) ^ 10 ≤ Real.exp (10 * (Real.log 2 + 30 * y ^ eθ * Real.log y)))
    (hC : ((y ^ eρ / Real.log y ^ 21) / w) ^ w ≤ (C : ℝ) * (lx * Real.log lx))
    (hCy : Real.log (C : ℝ) ≤ y) (hA : A ≤ H * lam ^ 10) (hAC : A ≤ C) :
    (4 : ℝ) ≤ ((C - A : ℕ) : ℝ) ∧ Real.log ((C - A : ℕ) : ℝ) ≤ y ∧
      (1 - ι) * (1 - 3 * ε) * r * (w * Real.log y) ≤
        (1 - ι) * Real.log ((C - A : ℕ) : ℝ) - Real.log 2 := by
  have hly0 : (0 : ℝ) < Real.log y := by linarith
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hCl := pool_C hy0 hly hw1 hwW hρeq hB hlx1 hlxy hC
  have hWpos : 0 ≤ y ^ e := Real.rpow_nonneg hy0.le e
  have hWl0 : 0 ≤ y ^ e / 2 * Real.log y := mul_nonneg (div_nonneg hWpos two_pos.le) hly0.le
  have hwly : y ^ e / 2 * Real.log y ≤ w * Real.log y := mul_le_mul_of_nonneg_right hwW2 hly0.le
  have hX : 1 / 20 * (y ^ e / 2 * Real.log y) ≤ r * (w * Real.log y) :=
    mul_le_mul hr hwly hWl0 (by linarith)
  have hX0 : 0 ≤ r * (w * Real.log y) := by linarith
  have h21 : 21 * Real.log (Real.log y) ≤ ε * r * Real.log y := by
    have := mul_le_mul_of_nonneg_left hr (mul_nonneg hε0.le hly0.le)
    linarith
  have hQ1 : (1 - ε) * (r * (w * Real.log y)) - 4 * Real.log y ≤
      w * (r * Real.log y - 21 * Real.log (Real.log y)) - 4 * Real.log y := by
    have := mul_le_mul_of_nonneg_left h21 (Nat.cast_nonneg w : (0:ℝ) ≤ w)
    linarith
  have h78 : 7 / 8 * (r * (w * Real.log y)) ≤ (1 - ε) * (r * (w * Real.log y)) :=
    mul_le_mul_of_nonneg_right (by linarith) hX0
  have hq4 := mul_le_mul_of_nonneg_right hWθ hly0.le
  have hq5 := mul_le_mul_of_nonneg_right hWH hly0.le
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hlH : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have hq6 : Real.log (2 * (H : ℝ)) ≤ Real.log (2 * (H : ℝ)) * Real.log y :=
    le_mul_of_one_le_right hlH hly
  have hWl : 0 ≤ y ^ e * Real.log y := mul_nonneg hWpos hly0.le
  have hQ2 : Real.log (2 * (H : ℝ)) + 10 * (Real.log 2 + 30 * y ^ eθ * Real.log y) ≤
      w * (r * Real.log y - 21 * Real.log (Real.log y)) - 4 * Real.log y := by
    linarith
  have hX2 := (Real.exp_le_exp.mpr hQ2).trans hCl
  rw [Real.exp_add, Real.exp_log (by linarith : (0:ℝ) < 2 * H)] at hX2
  have hAr : (A : ℝ) ≤ H * Real.exp (10 * (Real.log 2 + 30 * y ^ eθ * Real.log y)) := by
    have : (A : ℝ) ≤ (H : ℝ) * (lam : ℝ) ^ 10 := by exact_mod_cast hA
    exact this.trans (mul_le_mul_of_nonneg_left hlam10 (Nat.cast_nonneg _))
  have hNC : ((C - A : ℕ) : ℝ) = C - A := Nat.cast_sub hAC
  have hN2 : (C : ℝ) / 2 ≤ ((C - A : ℕ) : ℝ) := by rw [hNC]; linarith
  have hCpos : (0 : ℝ) < C := lt_of_lt_of_le (Real.exp_pos _) hCl
  have hN0 : (0 : ℝ) < ((C - A : ℕ) : ℝ) := lt_of_lt_of_le (by linarith) hN2
  have hlogN : w * (r * Real.log y - 21 * Real.log (Real.log y)) - 4 * Real.log y - Real.log 2 ≤
      Real.log ((C - A : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le hN0, Real.exp_sub, Real.exp_log two_pos]
    exact (div_le_div_of_nonneg_right hCl two_pos.le).trans hN2
  have hεX : ε * (1 / 20 * (y ^ e / 2 * Real.log y)) ≤ ε * (r * (w * Real.log y)) :=
    mul_le_mul_of_nonneg_left hX hε0.le
  have hεWl : 140 * Real.log y ≤ ε * y ^ e * Real.log y := mul_le_mul_of_nonneg_right hεW hly0.le
  have hT : 2 ≤ 2 * ε * (r * (w * Real.log y)) - 4 * Real.log y - Real.log 2 := by linarith
  have hι1 : 0 ≤ 1 - ι := by linarith
  have hZ1 := mul_le_mul_of_nonneg_left hlogN hι1
  have hZ2 := mul_le_mul_of_nonneg_left hQ1 hι1
  have hZ3 := mul_le_mul_of_nonneg_left hT hι1
  have hWe : 1120 ≤ y ^ e := by
    have := mul_le_mul_of_nonneg_right hε1 hWpos; linarith
  have hWel := mul_le_mul_of_nonneg_right hWe hly0.le
  refine ⟨?_, ?_, by linarith⟩
  · have h3 : 3 ≤ Real.log ((C - A : ℕ) : ℝ) := by linarith
    have h4 := Real.add_one_le_exp 3
    have h5 := Real.exp_le_exp.mpr h3
    rw [Real.exp_log hN0] at h5
    linarith
  · exact (Real.log_le_log hN0 (Nat.cast_le.mpr (Nat.sub_le _ _))).trans hCy

/-- `binom(n, s) ≥ exp((1/2 − ι) J ((1 − ι) log n − log 2))` for `(1/2 − ι)J ≤ s ≤ J ≤ n^ι`. -/
private lemma choose_lower {n s : ℕ} {ι J : ℝ} (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (hn : (4:ℝ) ≤ n)
    (hJn : J ≤ (n:ℝ) ^ ι) (hs1 : (1 / 2 - ι) * J ≤ s) (hsJ : (s:ℝ) ≤ J) (hs0 : 1 ≤ s)
    (hZ : 0 ≤ (1 - ι) * Real.log n - Real.log 2) :
    Real.exp ((1 / 2 - ι) * J * ((1 - ι) * Real.log n - Real.log 2)) ≤ (n.choose s : ℝ) := by
  have hn0 : (0:ℝ) < n := by linarith
  have hJ2 : J ≤ (n:ℝ) / 2 := (half_bound hι hι' hn hJn).2
  have hsn : s ≤ n := by exact_mod_cast (show (s:ℝ) ≤ n by linarith)
  have hs0r : (0:ℝ) < s := by exact_mod_cast hs0
  have hnι : 0 < (n:ℝ) ^ ι := Real.rpow_pos_of_pos hn0 ι
  have hbdef : (n:ℝ) ^ (1 - ι) = n / (n:ℝ) ^ ι := by rw [Real.rpow_sub hn0, Real.rpow_one]
  have hb0 : (0:ℝ) < (n:ℝ) ^ (1 - ι) / 2 := div_pos (Real.rpow_pos_of_pos hn0 _) two_pos
  have hlogb : Real.log ((n:ℝ) ^ (1 - ι) / 2) = (1 - ι) * Real.log n - Real.log 2 := by
    rw [Real.log_div (Real.rpow_pos_of_pos hn0 _).ne' two_ne_zero, Real.log_rpow hn0]
  have hb1 : 1 ≤ (n:ℝ) ^ (1 - ι) / 2 := by
    rw [← Real.exp_log hb0, hlogb]; exact Real.one_le_exp hZ
  have hsub : ((n + 1 - s : ℕ) : ℝ) = n + 1 - s := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hq : (n:ℝ) ^ (1 - ι) / 2 ≤ ((n + 1 - s : ℕ) : ℝ) / s := by
    rw [hsub, hbdef, le_div_iff₀ hs0r]
    have h1 : (s:ℝ) ≤ (n:ℝ) ^ ι := hsJ.trans hJn
    have h2 : (n:ℝ) / (n:ℝ) ^ ι / 2 * s ≤ n / 2 := by
      rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hnι two_pos) two_pos]
      nlinarith [mul_le_mul_of_nonneg_left h1 hn0.le]
    linarith
  have hch : (((n + 1 - s : ℕ) : ℝ) / s) ^ s ≤ (n.choose s : ℝ) := by
    have h1 := Nat.pow_le_choose (α := ℝ) s n
    have h2 : ((s.factorial : ℕ) : ℝ) ≤ (s:ℝ) ^ s := by exact_mod_cast Nat.factorial_le_pow s
    have hf0 : (0:ℝ) < (s.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos s
    calc (((n + 1 - s : ℕ) : ℝ) / s) ^ s = ((n + 1 - s : ℕ) : ℝ) ^ s / (s:ℝ) ^ s := div_pow _ _ _
      _ ≤ ((n + 1 - s : ℕ) : ℝ) ^ s / (s.factorial : ℕ) :=
          div_le_div_of_nonneg_left (by positivity) hf0 h2
      _ ≤ _ := by exact_mod_cast h1
  calc Real.exp ((1 / 2 - ι) * J * ((1 - ι) * Real.log n - Real.log 2))
      ≤ Real.exp (s * ((1 - ι) * Real.log n - Real.log 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs1 hZ)
    _ = ((n:ℝ) ^ (1 - ι) / 2) ^ s := by
        rw [← hlogb, Real.exp_nat_mul, Real.exp_log hb0]
    _ ≤ (((n + 1 - s : ℕ) : ℝ) / s) ^ s := pow_le_pow_left₀ (by linarith) hq s
    _ ≤ _ := hch

/-- `(L k ℓ₀)⁻¹ J'^{−λ²−1}/2 ≥ exp(−(log 2 + 3y² + (λ²+1)ιy))`. -/
private lemma R_lower {ι y Lk : ℝ} {lam J' : ℕ} (hJ1 : (1:ℝ) ≤ J') (hJlog : Real.log J' ≤ ι * y)
    (hLk0 : 0 < Lk) (hLk : Real.log Lk ≤ 3 * y ^ 2) :
    Real.exp (-(Real.log 2 + 3 * y ^ 2 + ((lam:ℝ) ^ 2 + 1) * (ι * y))) ≤
      Lk⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2 := by
  have hJ0 : (0:ℝ) < J' := by linarith
  have hRHS : Lk⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2 = (2 * Lk * (J' : ℝ) ^ (lam ^ 2 + 1))⁻¹ := by
    rw [inv_pow]; ring
  have hJe : (J' : ℝ) ≤ Real.exp (ι * y) := by
    rw [← Real.exp_log hJ0]; exact Real.exp_le_exp.mpr hJlog
  have hJn : (J' : ℝ) ^ (lam ^ 2 + 1) ≤ Real.exp (((lam:ℝ) ^ 2 + 1) * (ι * y)) := by
    calc (J' : ℝ) ^ (lam ^ 2 + 1) ≤ Real.exp (ι * y) ^ (lam ^ 2 + 1) :=
          pow_le_pow_left₀ hJ0.le hJe _
      _ = Real.exp (((lam ^ 2 + 1 : ℕ) : ℝ) * (ι * y)) := (Real.exp_nat_mul _ _).symm
      _ = _ := by norm_num
  have hLke : Lk ≤ Real.exp (3 * y ^ 2) := by
    rw [← Real.exp_log hLk0]; exact Real.exp_le_exp.mpr hLk
  have hD : 2 * Lk * (J' : ℝ) ^ (lam ^ 2 + 1) ≤
      Real.exp (Real.log 2 + 3 * y ^ 2 + ((lam:ℝ) ^ 2 + 1) * (ι * y)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos]
    have := mul_le_mul hLke hJn (by positivity) (Real.exp_pos _).le
    linarith
  rw [hRHS, Real.exp_neg]
  exact inv_anti₀ (mul_pos (mul_pos two_pos hLk0) (pow_pos hJ0 _)) hD

private lemma cancel_aux {p q r a b d : ℝ} (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    p / d * q * (r * a / b) * d * (b / a) = p * q * r := by
  field_simp

private lemma lx_aux {V a : ℝ} (ha : a ≠ 0) : V / a + V = (1 + a) / a * V := by
  field_simp

/-- The final comparison of the exponents. -/
private lemma core {E η δ ε ι c r V J lP S Z₁ Z₂ Err : ℝ}
    (hE1 : E ≤ 1) (hδ0 : 0 < δ) (hδE : δ ≤ E) (hδη : δ ≤ η) (hε : ε = δ / 8)
    (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (hEid : (1 - 2 * ι) * (1 - ι) * r = E * (1 + 2 * ι) * c)
    (hQ : 0 < (1 + 2 * ι) * c * V * J) (hJ0 : 0 ≤ J)
    (hlP0 : 0 ≤ lP) (hlP : lP ≤ (1 + ε) * (c * V)) (hS0 : 0 ≤ S)
    (hS : S ≤ (1 + ε) * ((1 + 2 * ι) * J))
    (hZ₁ : (1 - ι) * (1 - 3 * ε) * r * V ≤ Z₁) (hZ₂ : (1 - ι) * (1 - 3 * ε) * r * V ≤ Z₂)
    (hErr : Err ≤ ε * ((1 + 2 * ι) * c * V * J)) :
    S * lP * (E - η) < (1 / 2 - ι) * J * (Z₁ + Z₂) - Err := by
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = (1 + 2 * ι) * c * V * J := ⟨_, rfl⟩
  rw [← hQdef] at hQ hErr
  subst hε
  have a1 : S * lP * (E - η) ≤ S * lP * (E - δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hS0 hlP0)
  have a2 : S * lP ≤ ((1 + δ / 8) * ((1 + 2 * ι) * J)) * ((1 + δ / 8) * (c * V)) :=
    mul_le_mul hS hlP hlP0 (mul_nonneg (by linarith) (mul_nonneg (by linarith) hJ0))
  have a3 := mul_le_mul_of_nonneg_right a2 (by linarith : 0 ≤ E - δ)
  have a4 : ((1 + δ / 8) * ((1 + 2 * ι) * J)) * ((1 + δ / 8) * (c * V)) * (E - δ) =
      (1 + δ / 8) ^ 2 * (E - δ) * Q := by rw [hQdef]; ring
  have a5 : (1 / 2 - ι) * J * (2 * ((1 - ι) * (1 - 3 * (δ / 8)) * r * V)) ≤
      (1 / 2 - ι) * J * (Z₁ + Z₂) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hJ0)
  have a6 : (1 / 2 - ι) * J * (2 * ((1 - ι) * (1 - 3 * (δ / 8)) * r * V)) =
      (1 - 3 * (δ / 8)) * E * Q := by
    have e1 : (1 / 2 - ι) * J * (2 * ((1 - ι) * (1 - 3 * (δ / 8)) * r * V)) =
        (1 - 3 * (δ / 8)) * ((1 - 2 * ι) * (1 - ι) * r) * V * J := by ring
    rw [e1, hEid, hQdef]; ring
  have a8 : (1 + δ / 8) ^ 2 * (E - δ) + δ / 8 < (1 - 3 * (δ / 8)) * E := by
    have h1 : 0 < δ * (7 / 8 - 5 / 8 * E) := mul_pos hδ0 (by linarith)
    have h2 : 0 ≤ δ * δ * (1 / 4 - E / 64) := mul_nonneg (mul_nonneg hδ0.le hδ0.le) (by linarith)
    have h3 : 0 ≤ δ * δ * δ := by positivity
    linarith
  have a9 := mul_lt_mul_of_pos_right a8 hQ
  linarith

end P246fNumfinal

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_numfinal (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ H : ℕ) (hℓ₀ : 0 < ℓ₀) (hH : 1 ≤ H)
    (η : ℝ) (hη : 0 < η) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ), w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam L k₁ k₂ C₁ C₂ A₁ A₂ J' : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
      Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k₁ → (k₁ : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₁ : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (C₁ : ℝ) ≤ y → A₁ ≤ H * lam ^ 10 → A₁ ≤ C₁ →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k₂ → (k₂ : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₂ : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (C₂ : ℝ) ≤ y → A₂ ≤ H * lam ^ 10 → A₂ ≤ C₂ →
      lam ^ 20 ≤ J' → (J' : ℝ) ≤ ((C₁ - A₁ : ℕ) : ℝ) ^ ι → (J' : ℝ) ≤ ((C₂ - A₂ : ℕ) : ℝ) ^ ι →
      (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ^ ((2 * H * (lam ^ 10 : ℕ) + (1 + 2 * ι) * J' : ℝ))) ^ ((1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) - η) <
        (1 / 2 * (((C₁ - A₁).choose ⌈(1 / 2 - ι) * (J' : ℝ)⌉₊ : ℕ) : ℝ) * (((L * k₂ * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2)) *
        (1 / 2 * (((C₂ - A₂).choose ⌈(1 / 2 - ι) * (J' : ℝ)⌉₊ : ℕ) : ℝ) * (((L * k₁ * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2)) := by
  have ha0 : (0:ℝ) < 1 / 5 - 5 * ι := by linarith
  have hb0 : (0:ℝ) < 6 / 5 - 5 * ι := by linarith
  have hι2 : (0:ℝ) < 1 + 2 * ι := by linarith
  have hr0 : (0:ℝ) < 1 / 18 - 3 * ι := by linarith
  have hι1 : (0:ℝ) < 1 - ι := by linarith
  have hι21 : (0:ℝ) < 1 - 2 * ι := by linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = (1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) *
      ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (6 / 5 - 5 * ι) / (1 / 5 - 5 * ι) := ⟨_, rfl⟩
  have hne1 : (1 + 2 * ι) ≠ 0 := hι2.ne'
  have hne2 : (6 / 5 - 5 * ι) ≠ 0 := hb0.ne'
  have hne3 : (1 / 5 - 5 * ι) ≠ 0 := ha0.ne'
  have hEid : (1 - 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι)) = E * (1 + 2 * ι) * c := by
    rw [hEdef, hcdef]; exact (P246fNumfinal.cancel_aux hne1 hne3 hne2).symm
  have hE0 : 0 < E := by
    rw [hEdef]
    exact mul_pos (mul_pos (div_pos hι21 hι2) hι1) (div_pos (mul_pos (mul_pos hr0 hι1) ha0) hb0)
  have hc1 : (1:ℝ) ≤ c := by rw [hcdef, le_div_iff₀ ha0]; linarith
  have hE1 : E ≤ 1 := by
    have p1 : (1 - 2 * ι) * (1 - ι) ≤ 1 := by nlinarith
    have p3 : (1 / 18 - 3 * ι) * (1 - ι) ≤ 1 := by nlinarith
    have h1 : (1 - 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι)) ≤ 1 :=
      mul_le_one₀ p1 (mul_pos hr0 hι1).le p3
    have h2 : 1 ≤ (1 + 2 * ι) * c := one_le_mul_of_one_le_of_one_le (by linarith) hc1
    have h3 := mul_le_mul_of_nonneg_left h2 hE0.le
    have e : E * ((1 + 2 * ι) * c) = E * (1 + 2 * ι) * c := by ring
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min η E := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min hη hE0
  have hδE : δ ≤ E := by rw [hδdef]; exact min_le_right _ _
  have hδη : δ ≤ η := by rw [hδdef]; exact min_le_left _ _
  have hε0 : 0 < δ / 8 := by positivity
  have hε1 : δ / 8 ≤ 1 / 8 := by linarith
  obtain ⟨y₀, hy₀⟩ :=
    Filter.eventually_atTop.mp (P246fNumfinal.ev_facts ι hι hι' H ℓ₀ (δ / 8) hε0)
  refine ⟨y₀, fun y hy w t x hw ht hx lam L k₁ k₂ C₁ C₂ A₁ A₂ J' hlo hup hL hL1 hk1 hk1x hC1 hCy1
    hA1 hAC1 _ _ hk2 hk2x hC2 hCy2 hA2 hAC2 hJ hJ1 hJ2 => ?_⟩
  rw [← hEdef]
  obtain ⟨hy2, hεly, hW2, hW6, hB, hll, hWθ, hWH, hεW, hθl, hℓy, hεy⟩ := hy₀ y hy
  have hy0 : (0 : ℝ) < y := by linarith only [hy2]
  have hy1 : (1 : ℝ) ≤ y := by linarith only [hy2]
  have hly0 : 0 < Real.log y := Real.log_pos (by linarith only [hy2])
  have hly : 1 ≤ Real.log y := by
    have := mul_le_mul_of_nonneg_right hε1 hly0.le; linarith only [this, hεly]
  have hr : (1 : ℝ) / 20 ≤ (1 / 18 - 3 * ι) * (1 - ι) := by nlinarith only [hι, hι']
  obtain ⟨hw1, hwW, hwW2, -, hlx, hlx1, -, hlxy, hP2, hlogP, -⟩ :=
    P246fNumfinal.setup_wx hly hW2 hW6 (by linarith only [hι']) (by linarith only [hι]) hw ht hx
  obtain ⟨hlam0, hlam_lo, hlamn⟩ := P246fNumfinal.lam_facts hly (by norm_num : (0:ℝ) < 1)
    (by linarith only [hθl]) hlo hup
  have hyl : y ≤ (lam : ℝ) := by
    calc y = Real.exp (Real.log y) := (Real.exp_log hy0).symm
      _ ≤ Real.exp (Real.log lam) := Real.exp_le_exp.mpr (by linarith only [hlam_lo])
      _ = lam := Real.exp_log hlam0
  have hlam1 : (1:ℝ) ≤ lam := by linarith only [hyl, hy1]
  have hρeq : y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) =
      y ^ ((1 / 18 - 3 * ι) * (1 - ι)) := by
    rw [← Real.rpow_sub hy0]; congr 1; ring
  have hlam10 : (lam : ℝ) ^ 10 ≤
      Real.exp (10 * (Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y)) := by
    exact_mod_cast hlamn 10
  obtain ⟨hN1, hN1y, hZ1⟩ := P246fNumfinal.pool_Z hι hι' hε0 hε1 hy0 hly hH hw1 hwW hwW2 hρeq hr
    hB hll hWθ hWH hεW hlx1 hlxy hlam10 hC1 hCy1 hA1 hAC1
  obtain ⟨hN2, -, hZ2⟩ := P246fNumfinal.pool_Z hι hι' hε0 hε1 hy0 hly hH hw1 hwW hwW2 hρeq hr
    hB hll hWθ hWH hεW hlx1 hlxy hlam10 hC2 hCy2 hA2 hAC2
  -- `J'` and `s₀`
  have hJr : (lam : ℝ) ^ 20 ≤ J' := by exact_mod_cast hJ
  have hJ'1 : (1 : ℝ) ≤ J' := le_trans (one_le_pow₀ hlam1) hJr
  have hN10 : (0:ℝ) < ((C₁ - A₁ : ℕ) : ℝ) := by linarith only [hN1]
  have hJlog : Real.log J' ≤ ι * y := by
    calc Real.log J' ≤ Real.log (((C₁ - A₁ : ℕ) : ℝ) ^ ι) :=
          Real.log_le_log (by linarith only [hJ'1]) hJ1
      _ = ι * Real.log ((C₁ - A₁ : ℕ) : ℝ) := Real.log_rpow hN10 ι
      _ ≤ ι * y := mul_le_mul_of_nonneg_left hN1y hι.le
  have hs1 : (1 / 2 - ι) * (J' : ℝ) ≤ (⌈(1 / 2 - ι) * (J' : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hsJ : (⌈(1 / 2 - ι) * (J' : ℝ)⌉₊ : ℝ) ≤ J' := by
    have : ⌈(1 / 2 - ι) * (J' : ℝ)⌉₊ ≤ J' :=
      Nat.ceil_le.mpr (by nlinarith only [hJ'1, hι, hι'])
    exact_mod_cast this
  have hs0 : 1 ≤ ⌈(1 / 2 - ι) * (J' : ℝ)⌉₊ := Nat.ceil_pos.mpr (by nlinarith only [hJ'1, hι, hι'])
  have hV0 : 0 ≤ (w : ℝ) * Real.log y := mul_nonneg (Nat.cast_nonneg _) hly0.le
  have hX0 : 0 ≤ (1 - ι) * (1 - 3 * (δ / 8)) * ((1 / 18 - 3 * ι) * (1 - ι)) * (w * Real.log y) :=
    mul_nonneg (mul_nonneg (mul_nonneg hι1.le (by linarith only [hε1]))
      (by linarith only [hr])) hV0
  have hch1 := P246fNumfinal.choose_lower hι hι' hN1 hJ1 hs1 hsJ hs0 (le_trans hX0 hZ1)
  have hch2 := P246fNumfinal.choose_lower hι hι' hN2 hJ2 hs1 hsJ hs0 (le_trans hX0 hZ2)
  -- `L k ℓ₀`
  have hLy : Real.log (L : ℝ) ≤ y :=
    hL.trans (Real.rpow_le_self_of_one_le hy1 (by linarith only [hι]))
  obtain ⟨hLk10, hLk1⟩ := P246fNumfinal.logLkl hy1 hLy hL1 hk1 hk1x hlxy hℓ₀ hℓy
  obtain ⟨hLk20, hLk2⟩ := P246fNumfinal.logLkl hy1 hLy hL1 hk2 hk2x hlxy hℓ₀ hℓy
  have hR1 := P246fNumfinal.R_lower (lam := lam) hJ'1 hJlog hLk10 hLk1
  have hR2 := P246fNumfinal.R_lower (lam := lam) hJ'1 hJlog hLk20 hLk2
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = Real.log 2 + 3 * y ^ 2 + ((lam:ℝ) ^ 2 + 1) * (ι * y) :=
    ⟨_, rfl⟩
  rw [← hedef] at hR1 hR2
  obtain ⟨Z₁, hZ₁def⟩ : ∃ Z : ℝ, Z = (1 - ι) * Real.log ((C₁ - A₁ : ℕ) : ℝ) - Real.log 2 :=
    ⟨_, rfl⟩
  obtain ⟨Z₂, hZ₂def⟩ : ∃ Z : ℝ, Z = (1 - ι) * Real.log ((C₂ - A₂ : ℕ) : ℝ) - Real.log 2 :=
    ⟨_, rfl⟩
  rw [← hZ₁def] at hch1 hZ1
  rw [← hZ₂def] at hch2 hZ2
  -- the right side
  have h4 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [Real.exp_neg, show (2:ℝ) * Real.log 2 = ((2:ℕ):ℝ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log two_pos]; norm_num
  have hF1 := mul_le_mul (mul_le_mul_of_nonneg_left hch1 (by norm_num : (0:ℝ) ≤ 1 / 2)) hR2
    (Real.exp_pos _).le (by positivity)
  have hF2 := mul_le_mul (mul_le_mul_of_nonneg_left hch2 (by norm_num : (0:ℝ) ≤ 1 / 2)) hR1
    (Real.exp_pos _).le (by positivity)
  have hRHS := mul_le_mul hF1 hF2 (by positivity) (le_trans (by positivity) hF1)
  have hexp : Real.exp ((1 / 2 - ι) * (J' : ℝ) * (Z₁ + Z₂) - (2 * e + 2 * Real.log 2)) =
      1 / 2 * Real.exp ((1 / 2 - ι) * (J' : ℝ) * Z₁) * Real.exp (-e) *
        (1 / 2 * Real.exp ((1 / 2 - ι) * (J' : ℝ) * Z₂) * Real.exp (-e)) := by
    rw [show (1 / 2 - ι) * (J' : ℝ) * (Z₁ + Z₂) - (2 * e + 2 * Real.log 2) =
      (1 / 2 - ι) * (J' : ℝ) * Z₁ + (1 / 2 - ι) * (J' : ℝ) * Z₂ + -e + -e + -(2 * Real.log 2) by
      ring, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, h4]
    ring
  rw [← hexp] at hRHS
  -- the left side
  have hP0 : (0:ℝ) < ((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
  rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hP0 _), Real.log_rpow hP0]
  refine lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) hRHS
  -- the bounds fed to `core`
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlP0 : 0 ≤ Real.log ((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) hP2 : 1 ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1))
  have hw1r : (1:ℝ) ≤ w := by exact_mod_cast hw1
  have hV1 : 1 ≤ (w : ℝ) * Real.log y := one_le_mul_of_one_le_of_one_le hw1r hly
  have hlxc : Real.log x + w * Real.log y = c * (w * Real.log y) := by
    rw [hlx, hcdef, show (6 / 5 : ℝ) - 5 * ι = 1 + (1 / 5 - 5 * ι) by ring]
    exact P246fNumfinal.lx_aux hne3
  have hcV : (w : ℝ) * Real.log y ≤ c * (w * Real.log y) := le_mul_of_one_le_left hV0 hc1
  have hεV : δ / 8 * Real.log y ≤ δ / 8 * (w * Real.log y) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hly0.le hw1r) hε0.le
  have hεcV := mul_le_mul_of_nonneg_left hcV hε0.le
  have hlP : Real.log ((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (1 + δ / 8) * (c * (w * Real.log y)) := by
    linarith only [hlogP, hlxc, hεV, hεcV, hεly, hl2]
  have hS0 : (0:ℝ) ≤ 2 * (H : ℝ) * ((lam ^ 10 : ℕ) : ℝ) + (1 + 2 * ι) * J' :=
    add_nonneg (by positivity) (mul_nonneg hι2.le (Nat.cast_nonneg _))
  have hεl : 13 + 2 * (H : ℝ) ≤ δ / 8 * lam :=
    hεy.trans (mul_le_mul_of_nonneg_left hyl hε0.le)
  have hH0 : (0:ℝ) ≤ H := Nat.cast_nonneg H
  have hl19 : (0:ℝ) ≤ (lam:ℝ) ^ 19 := pow_nonneg (by linarith only [hlam1]) 19
  have hS : 2 * (H : ℝ) * ((lam ^ 10 : ℕ) : ℝ) + (1 + 2 * ι) * J' ≤
      (1 + δ / 8) * ((1 + 2 * ι) * J') := by
    rw [Nat.cast_pow]
    have h2 := mul_le_mul_of_nonneg_right (by linarith only [hεl] : 2 * (H:ℝ) ≤ δ / 8 * lam) hl19
    have h3 : (lam:ℝ) ^ 10 ≤ (lam:ℝ) ^ 19 := pow_le_pow_right₀ hlam1 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hH0] : (0:ℝ) ≤ 2 * H)
    have h5 := mul_le_mul_of_nonneg_left hJr hε0.le
    have h6 : 0 ≤ δ / 8 * ι * (J' : ℝ) := mul_nonneg (mul_nonneg hε0.le hι.le) (Nat.cast_nonneg _)
    have e : δ / 8 * (lam:ℝ) * (lam:ℝ) ^ 19 = δ / 8 * (lam:ℝ) ^ 20 := by ring
    linarith only [h2, h4, h5, h6, e]
  have hQ1 : 1 ≤ (1 + 2 * ι) * c * (w * Real.log y) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hι]) hc1) hV1
  have hQ : 0 < (1 + 2 * ι) * c * (w * Real.log y) * J' := by nlinarith only [hQ1, hJ'1]
  have hErr : 2 * e + 2 * Real.log 2 ≤ δ / 8 * ((1 + 2 * ι) * c * (w * Real.log y) * J') := by
    rw [hedef]
    have e1 : ι * y ≤ lam := by
      have := mul_le_mul_of_nonneg_right (by linarith only [hι'] : ι ≤ 1) hy0.le
      linarith only [this, hyl]
    have e2 : ((lam:ℝ) ^ 2 + 1) * (ι * y) ≤ ((lam:ℝ) ^ 2 + 1) * lam :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have e3 : y ^ 2 ≤ (lam:ℝ) ^ 2 := pow_le_pow_left₀ hy0.le hyl 2
    have e4 : (lam:ℝ) ≤ (lam:ℝ) ^ 3 := le_self_pow₀ hlam1 (by norm_num)
    have e5 : (lam:ℝ) ^ 2 ≤ (lam:ℝ) ^ 3 := pow_le_pow_right₀ hlam1 (by norm_num)
    have e6 : (1:ℝ) ≤ (lam:ℝ) ^ 3 := one_le_pow₀ hlam1
    have e7 : (lam:ℝ) ^ 3 ≤ (lam:ℝ) ^ 19 := pow_le_pow_right₀ hlam1 (by norm_num)
    have hH1r : (1:ℝ) ≤ H := by exact_mod_cast hH
    have e8 := mul_le_mul_of_nonneg_right (by linarith only [hεl, hH1r] : (15:ℝ) ≤ δ / 8 * lam) hl19
    have e9 := mul_le_mul_of_nonneg_left hJr hε0.le
    have e10 := mul_le_mul_of_nonneg_left hQ1 (mul_nonneg hε0.le (Nat.cast_nonneg J'))
    have e11 : δ / 8 * (lam:ℝ) * (lam:ℝ) ^ 19 = δ / 8 * (lam:ℝ) ^ 20 := by ring
    linarith only [e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hl2, hl19]
  exact P246fNumfinal.core hE1 hδ0 hδE hδη rfl hι hι' hEid hQ (Nat.cast_nonneg _) hlP0 hlP hS0 hS
    hZ1 hZ2 hErr
