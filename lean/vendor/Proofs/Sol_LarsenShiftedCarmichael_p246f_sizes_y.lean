/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_sizes_y`, Prove2Me theorem d650bb76-ff03-569e-8fea-8df0982fa654
  https://prove2.me/theorems/d650bb76-ff03-569e-8fea-8df0982fa654
Submission ef4d3fbf-fde6-4f76-bd28-c228cad1da64 by vincentmele,
  submitted 2026-12-30 05:23 UTC, accepted 2026-12-30 05:25 UTC.
Statement by vincentmele, published 2026-12-30 05:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:25 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_y`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! The conclusions in `y` alone. Write `A = y^θ'`, `w = ⌊A⌋`, `k = 1/(1/5 - 5ι) ∈ [5, 6]`. Then
`A/2 ≤ w ≤ A ≤ y`, `t = y^w ≥ y`, `x = t^k ≥ t² ≥ t + 1`, `log x = k w log y ∈ [5 w log y, 6 w log y]`, so
`A ≤ log x ≤ y²` and `log y / 7 ≤ log log x ≤ 2 log y`. Every conclusion follows from these and from finitely
many eventual facts in `y` (`C log^k y ≤ y^ε`, `y^ε → ∞`, `log y → ∞`):
`x + 1 < (√y)^w x / log³ x` because `log (2 log³ x) ≤ log 2 + 6 log y < w log y / 2`;
`⌊y⌋^w ⌊x⌋ + 1 ≤ t x + 1 ≤ x²`; and for the pair, with `p = log x`, `q = log log x`, `u = x/(pq)`,
the error term is `u (2q/p + K ℓ₀/q) < (c/2) u`, half of the lower bound `c u` for `K₁, K₂`. -/

namespace P246fSizesY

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

/-- Elementary facts on the scales `w`, `t`, `x`. -/
private lemma scale {ι : ℝ} (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) {y : ℝ} (hy : 16 ≤ y) {w : ℕ} {t x : ℝ}
    (hw : w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊) (ht : t = y ^ w)
    (hx : x = t ^ (1 / (1 / 5 - 5 * ι)))
    (hA : 30 ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))) (hYy : 6 * Real.log y ≤ y) :
    1 ≤ Real.log y ∧ (w : ℝ) ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ∧
    y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) / 2 ≤ w ∧ 2 ≤ t ∧ t + 1 ≤ x ∧ y ≤ x ∧
    Real.log x = (1 / (1 / 5 - 5 * ι)) * (w * Real.log y) ∧
    5 * (w * Real.log y) ≤ Real.log x ∧ Real.log x ≤ 6 * (w * Real.log y) ∧
    Real.log (Real.log x) ≤ 2 * Real.log y ∧
    y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ≤ Real.log x := by
  have hy0 : 0 < y := by linarith
  have hY1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  set A := y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) with hAdef
  have hwA : (w : ℝ) ≤ A := by rw [hw]; exact Nat.floor_le (by linarith)
  have hAw : A < w + 1 := by rw [hw]; exact Nat.lt_floor_add_one A
  have hw2 : A / 2 ≤ w := by linarith
  have hw1 : (1 : ℝ) ≤ w := by linarith
  have hAy : A ≤ y := by
    have : A ≤ y ^ (1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [mul_pos hι hι])
    rwa [Real.rpow_one] at this
  have hty : y ≤ t := by
    rw [ht]
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ w := pow_le_pow_right₀ (by linarith) (by exact_mod_cast hw1)
  have hα : 0 < 1 / 5 - 5 * ι := by linarith
  have hk5 : (5:ℝ) ≤ 1 / (1 / 5 - 5 * ι) := by rw [le_div_iff₀ hα]; linarith
  have hk6 : 1 / (1 / 5 - 5 * ι) ≤ (6:ℝ) := by rw [div_le_iff₀ hα]; linarith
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
  have h6 : Real.log x ≤ 6 * (w * Real.log y) := by
    rw [hlogx]; exact mul_le_mul_of_nonneg_right hk6 hwY
  have hwwY : (w:ℝ) ≤ w * Real.log y := by nlinarith
  have hAlx : A ≤ Real.log x := by linarith
  have hlx0 : 0 < Real.log x := by linarith
  have hll : Real.log (Real.log x) ≤ 2 * Real.log y := by
    have hm : (w:ℝ) * (6 * Real.log y) ≤ y * y :=
      mul_le_mul (le_trans hwA hAy) hYy (by linarith) (by linarith)
    have h1 : Real.log x ≤ y ^ 2 := by nlinarith
    calc Real.log (Real.log x) ≤ Real.log (y ^ 2) := Real.log_le_log hlx0 h1
      _ = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  exact ⟨hY1, hwA, hw2, by linarith, htx, by linarith, hlogx, h5, h6, hll, hAlx⟩

end P246fSizesY

set_option maxHeartbeats 800000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_y (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ n B₀ : ℕ) (c X₀ : ℝ)
    (hc : 0 < c) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      16 ≤ y ∧ y ≤ x ∧ 8 ≤ x ∧ X₀ ≤ x ∧ (B₀ : ℝ) < x ∧ (ℓ₀ : ℝ) < y ^ ((1 : ℝ) / 6 - ι) ∧
      Real.sqrt y ≤ y / (2 ^ 6 * Real.log y ^ 10) ∧
      x + 1 < Real.sqrt y ^ w * (x / Real.log x ^ 3) ∧
      (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x ^ (2 : ℝ)) ∧
      (∀ K₁c K₂c : ℝ, c * x / (Real.log x * Real.log (Real.log x)) ≤ K₁c →
        c * x / (Real.log x * Real.log (Real.log x)) ≤ K₂c →
        K₁c * (2 * x / Real.log x ^ 2 + (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x /
            (Real.log x * Real.log (Real.log x) ^ 2)) +
          K₂c * (2 * x / Real.log x ^ 2 + (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x /
            (Real.log x * Real.log (Real.log x) ^ 2)) < K₁c * K₂c) := by
  have hθ' : (1:ℝ) / 7 ≤ 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) := by nlinarith
  have hev := ((Filter.eventually_ge_atTop (16:ℝ)).and ((Filter.eventually_ge_atTop X₀).and
    (Filter.eventually_gt_atTop (B₀:ℝ)))).and
    (((tendsto_rpow_atTop (show (0:ℝ) < 1 / 6 - ι by linarith)).eventually_gt_atTop (ℓ₀:ℝ)).and
    (((tendsto_rpow_atTop
      (show (0:ℝ) < 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) by linarith)).eventually_ge_atTop 30).and
    ((P246fSizesY.ev_logpow 1 one_pos 6).and
    ((P246fSizesY.ev_logpow 10 (show (0:ℝ) < 1 / 2 by norm_num) 64).and
    ((P246fSizesY.ev_logpow 1 (show (0:ℝ) < 1 / 7 by norm_num) (16 / c)).and
    (Real.tendsto_log_atTop.eventually_ge_atTop
      (7 * (4 * (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ / c) + 7)))))))
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨y₀, fun y hy w t x hw ht hx => ?_⟩
  obtain ⟨⟨h16, hX, hB⟩, hℓ, hA30, hYy, h7, hc7, hYl⟩ := hy₀ y hy
  rw [pow_one, Real.rpow_one] at hYy
  rw [pow_one] at hc7
  obtain ⟨hY1, hwA, hw2, ht2, htx, hyx, hlogx, h5, h6, hll, hAlx⟩ :=
    P246fSizesY.scale hι hι' h16 hw ht hx hA30 hYy
  have hy0 : 0 < y := by linarith
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hlx0 : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by linarith
  -- √y ≤ y / (2^6 log^10 y)
  have c7 : Real.sqrt y ≤ y / (2 ^ 6 * Real.log y ^ 10) := by
    have h7' : 64 * Real.log y ^ 10 ≤ Real.sqrt y := by rw [Real.sqrt_eq_rpow]; exact h7
    rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos (by linarith) 10))]
    calc Real.sqrt y * (2 ^ 6 * Real.log y ^ 10) ≤ Real.sqrt y * Real.sqrt y := by
          apply mul_le_mul_of_nonneg_left _ hsq.le; norm_num; linarith
      _ = y := Real.mul_self_sqrt hy0.le
  -- x + 1 < (√y)^w (x / log³ x)
  have c8 : x + 1 < Real.sqrt y ^ w * (x / Real.log x ^ 3) := by
    have hkey : 2 * Real.log x ^ 3 < Real.sqrt y ^ w := by
      have hw14 : (14:ℝ) ≤ w := by linarith
      have hpos : 0 < 2 * Real.log x ^ 3 := by have := pow_pos hlx0 3; linarith
      rw [← Real.log_lt_log_iff hpos (pow_pos hsq w), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_sqrt hy0.le]
      have hl2 := Real.log_two_lt_d9
      norm_num at hl2
      push_cast
      linarith [mul_le_mul_of_nonneg_right hw14 (show (0:ℝ) ≤ Real.log y by linarith)]
    have hq : 0 < x / Real.log x ^ 3 := div_pos (by linarith) (pow_pos hlx0 3)
    have he : 2 * x = (2 * Real.log x ^ 3) * (x / Real.log x ^ 3) := by
      field_simp
    calc x + 1 ≤ 2 * x := by linarith
      _ = (2 * Real.log x ^ 3) * (x / Real.log x ^ 3) := he
      _ < Real.sqrt y ^ w * (x / Real.log x ^ 3) := mul_lt_mul_of_pos_right hkey hq
  -- ⌊y⌋^w ⌊x⌋ + 1 ≤ x²
  have c9 : (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x ^ (2 : ℝ)) := by
    rw [Real.rpow_two]
    push_cast
    have h1 : (⌊y⌋₊ : ℝ) ^ w ≤ t := by
      rw [ht]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hy0.le) w
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h3 : (⌊y⌋₊ : ℝ) ^ w * ⌊x⌋₊ ≤ t * x := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)
    linarith [mul_le_mul_of_nonneg_right htx (show (0:ℝ) ≤ x by linarith)]
  refine ⟨h16, hyx, by linarith, by linarith, by linarith, hℓ, c7, c8, c9, ?_⟩
  -- the pair inequality
  intro K₁ K₂ hK₁ hK₂
  have hyA : y ^ ((1:ℝ) / 7) ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hθ'
  have hq7 : Real.log y / 7 ≤ Real.log (Real.log x) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hy0 _) hAlx
    rw [Real.log_rpow hy0] at h1
    linarith [mul_le_mul_of_nonneg_right hθ' (show (0:ℝ) ≤ Real.log y by linarith)]
  have hp7 : 16 / c * Real.log y ≤ Real.log x := by linarith
  set p := Real.log x with hp
  set q := Real.log p with hq
  set K := (1 + 2 ^ ((2 * n + 1 : ℝ) / ι) : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hq0 : 0 < q := by linarith
  have hi : 2 * q / p ≤ c / 4 := by
    rw [div_le_iff₀ hlx0]
    have h1 : c / 4 * (16 / c * Real.log y) ≤ c / 4 * p :=
      mul_le_mul_of_nonneg_left hp7 (by positivity)
    have h2 : c / 4 * (16 / c * Real.log y) = 4 * Real.log y := by field_simp; ring
    linarith
  have hii : K * ℓ₀ / q < c / 4 := by
    rw [div_lt_iff₀ hq0]
    have hq' : 4 * K * ℓ₀ / c + 1 ≤ q := by linarith
    have h1 : c / 4 * (4 * K * ℓ₀ / c + 1) ≤ c / 4 * q :=
      mul_le_mul_of_nonneg_left hq' (by positivity)
    have h2 : c / 4 * (4 * K * ℓ₀ / c + 1) = K * ℓ₀ + c / 4 := by field_simp
    linarith
  have hu0 : 0 < x / (p * q) := div_pos (by linarith) (mul_pos hlx0 hq0)
  have hE : 2 * x / p ^ 2 + K * ℓ₀ * x / (p * q ^ 2) = x / (p * q) * (2 * q / p + K * ℓ₀ / q) := by
    field_simp
  have he0 : c * x / (p * q) = c * (x / (p * q)) := by ring
  rw [he0] at hK₁ hK₂
  rw [hE]
  have hlt : x / (p * q) * (2 * q / p + K * ℓ₀ / q) < c * (x / (p * q)) / 2 := by
    calc x / (p * q) * (2 * q / p + K * ℓ₀ / q) < x / (p * q) * (c / 2) :=
          mul_lt_mul_of_pos_left (by linarith) hu0
      _ = c * (x / (p * q)) / 2 := by ring
  have hcu : 0 < c * (x / (p * q)) := mul_pos hc hu0
  have hK₁0 : 0 < K₁ := by linarith
  have hK₂0 : 0 < K₂ := by linarith
  have a1 := mul_lt_mul_of_pos_left hlt hK₁0
  have a2 := mul_lt_mul_of_pos_left hlt hK₂0
  have b1 : K₁ * (c * (x / (p * q)) / 2) ≤ K₁ * (K₂ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hK₁0.le
  have b2 : K₂ * (c * (x / (p * q)) / 2) ≤ K₂ * (K₁ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hK₂0.le
  linarith
