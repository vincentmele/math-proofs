/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_sizes_x`, Prove2Me theorem 61468963-3d8a-5094-a061-30083d392dc5
  https://prove2.me/theorems/61468963-3d8a-5094-a061-30083d392dc5
Submission 5feb2c37-6c32-4b4d-bd6b-274ad5a23ebf by vincentmele,
  submitted 2026-12-30 05:21 UTC, accepted 2026-12-30 05:22 UTC.
Statement by vincentmele, published 2026-12-30 05:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_x`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! Sizes of `x ^ ι`. Write `A = y^θ'`, `w = ⌊A⌋ ≥ A/2`, `u = log x ∈ [5 w log y, 6 w log y]` (`p246f_sizes_y`'s
scale facts) and `x^ι = exp (ι u)`. For large `y`, `A ≥ 30 + 2/ι + 120/ι^5 + 1`, so `ι w ≥ 1` and
`ι u ≥ 5 log y > log y` (hence `y < x^ι`, and `B₀ < y < x^ι`); and `u (log u)^3 ≤ u^4 < (ι u)^5 / 5! ≤ exp (ι u)`
since `u > 120/ι^5`. The last conjunct holds because `θ + ρ ≤ 1`, `log^20 y ≥ 1` and `log 2 < 1`. -/

namespace P246fSizesX

/-- `C log^k y ≤ y^ε` for large `y`. -/
private lemma ev_logpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ y : ℝ in Filter.atTop, C * Real.log y ^ k ≤ y ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).def (c := 1 / (|C| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with y hy hy1
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hp : 0 < y ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl k), Real.norm_of_nonneg hp.le] at hy
  have h1 : (|C| + 1) * Real.log y ^ k ≤ y ^ ε := by
    have := mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ |C| + 1)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  have h2 : C * Real.log y ^ k ≤ (|C| + 1) * Real.log y ^ k :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (pow_nonneg hl k)
  linarith

/-- Elementary facts on the scales `w`, `t`, `x` (as in `p246f_sizes_y`). -/
private lemma scale {ι : ℝ} (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) {y : ℝ} (hy : 16 ≤ y) {w : ℕ} {t x : ℝ}
    (hw : w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊) (ht : t = y ^ w)
    (hx : x = t ^ (1 / (1 / 5 - 5 * ι)))
    (hA : 30 ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))) :
    1 ≤ Real.log y ∧ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) / 2 ≤ w ∧ 2 ≤ t ∧ y ≤ x ∧
    5 * (w * Real.log y) ≤ Real.log x ∧
    y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ≤ Real.log x := by
  have hy0 : 0 < y := by linarith
  have hY1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  set A := y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) with hAdef
  have hAw : A < w + 1 := by rw [hw]; exact Nat.lt_floor_add_one A
  have hw2 : A / 2 ≤ w := by linarith
  have hw1 : (1 : ℝ) ≤ w := by linarith
  have hty : y ≤ t := by
    rw [ht]
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ w := pow_le_pow_right₀ (by linarith) (by exact_mod_cast hw1)
  have hα : 0 < 1 / 5 - 5 * ι := by linarith
  have hk5 : (5:ℝ) ≤ 1 / (1 / 5 - 5 * ι) := by rw [le_div_iff₀ hα]; linarith
  have ht0 : 0 < t := by linarith
  have hxt : t ^ (2:ℝ) ≤ x := by
    rw [hx]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_two] at hxt
  have htx : t + 1 ≤ x := by nlinarith
  have hlogx : Real.log x = (1 / (1 / 5 - 5 * ι)) * (w * Real.log y) := by
    rw [hx, Real.log_rpow ht0, ht, Real.log_pow]
  have hwY : 0 ≤ (w:ℝ) * Real.log y := by positivity
  have h5 : 5 * (w * Real.log y) ≤ Real.log x := by
    rw [hlogx]; exact mul_le_mul_of_nonneg_right hk5 hwY
  have hwwY : (w:ℝ) ≤ w * Real.log y := by nlinarith
  exact ⟨hY1, hw2, by linarith, by linarith, h5, by linarith⟩

end P246fSizesX

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_x (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (B₀ : ℕ) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      1 ≤ w ∧ (B₀ : ℝ) < x ^ ι ∧ y < x ^ ι ∧ 1 < x ^ ι ∧
      Real.log x * Real.log (Real.log x) ^ 3 < x ^ ι ∧
      y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 * Real.log 2 ≤ y := by
  have hθ' : (1:ℝ) / 7 ≤ 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) := by nlinarith
  have hι5 : 0 < ι ^ 5 := pow_pos hι 5
  have hev := ((Filter.eventually_ge_atTop (16:ℝ)).and (Filter.eventually_ge_atTop ((B₀:ℝ) + 1))).and
    ((tendsto_rpow_atTop
      (show (0:ℝ) < 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) by linarith)).eventually_ge_atTop
        (30 + 2 / ι + (120 / ι ^ 5 + 1)))
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨y₀, fun y hy w t x hw ht hx => ?_⟩
  obtain ⟨⟨h16, hB⟩, hA⟩ := hy₀ y hy
  have h2ι : 0 ≤ 2 / ι := by positivity
  have h120 : 0 ≤ 120 / ι ^ 5 := by positivity
  obtain ⟨hY1, hw2, ht2, hyx, h5, hAlx⟩ :=
    P246fSizesX.scale hι hι' h16 hw ht hx (by linarith)
  set A := y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) with hAdef
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have hw1 : (1 : ℝ) ≤ w := by linarith
  -- ι w ≥ 1
  have hιA : 2 ≤ ι * A := by
    have h1 : ι * (2 / ι) = 2 := by field_simp
    nlinarith
  have hιw : 1 ≤ ι * w := by nlinarith
  -- log y < ι log x
  have hlx : Real.log y < ι * Real.log x := by
    have h1 : ι * (5 * (w * Real.log y)) ≤ ι * Real.log x := mul_le_mul_of_nonneg_left h5 hι.le
    have h2 : ι * (5 * (w * Real.log y)) = 5 * (ι * w) * Real.log y := by ring
    have h3 : 5 * Real.log y ≤ 5 * (ι * w) * Real.log y := by nlinarith
    linarith
  have hxι : y < x ^ ι := by
    rw [← Real.log_lt_log_iff hy0 (Real.rpow_pos_of_pos hx0 ι), Real.log_rpow hx0]
    exact hlx
  -- log x (log log x)^3 < x^ι
  have hll : Real.log x * Real.log (Real.log x) ^ 3 < x ^ ι := by
    set u := Real.log x with hu
    have hu1 : 120 / ι ^ 5 + 1 ≤ u := by linarith
    have hu0 : 0 < u := by linarith
    have hlu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    have hlu : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu0]
    have h1 : u * Real.log u ^ 3 ≤ u * u ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlu0 hlu 3) hu0.le
    have hιu : 120 < ι ^ 5 * u := by
      have h' : ι ^ 5 * (120 / ι ^ 5 + 1) = 120 + ι ^ 5 := by field_simp
      nlinarith
    have h2 : u * u ^ 3 < (ι * u) ^ 5 / (Nat.factorial 5 : ℝ) := by
      have hf : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [hf, lt_div_iff₀ (by norm_num)]
      have hu4 : 0 < u ^ 4 := pow_pos hu0 4
      have e1 : (ι * u) ^ 5 = (ι ^ 5 * u) * u ^ 4 := by ring
      have e2 : u * u ^ 3 * 120 = 120 * u ^ 4 := by ring
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right hιu hu4
    have h3 : (ι * u) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (ι * u) :=
      Real.pow_div_factorial_le_exp _ (by positivity) 5
    have h4 : x ^ ι = Real.exp (ι * u) := by
      rw [Real.rpow_def_of_pos hx0, mul_comm]
    rw [h4]
    linarith
  refine ⟨by exact_mod_cast hw1, by linarith, hxι, by linarith, hll, ?_⟩
  -- the last conjunct
  have he : (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) ≤ (1 : ℝ) := by linarith
  have h1 : y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) ≤ y := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ y by linarith) he
    rwa [Real.rpow_one] at this
  have h0 : 0 ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) := (Real.rpow_pos_of_pos hy0 _).le
  have hL : (1 : ℝ) ≤ Real.log y ^ 20 := one_le_pow₀ hY1
  have h2 : y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) :=
    div_le_self h0 hL
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h3 : 0 ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 := by positivity
  calc y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 * Real.log 2
      ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 := mul_le_of_le_one_right h3 hl2
    _ ≤ y := h2.trans h1
