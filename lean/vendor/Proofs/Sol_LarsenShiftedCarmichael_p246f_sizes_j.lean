/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_sizes_j`, Prove2Me theorem 9f48f606-69bd-5068-b5cb-8c66ae6bfedd
  https://prove2.me/theorems/9f48f606-69bd-5068-b5cb-8c66ae6bfedd
Submission 4a76d1e7-ad1f-42de-97f6-94646af02c2e by vincentmele,
  submitted 2026-12-30 05:28 UTC, accepted 2026-12-30 05:32 UTC.
Statement by vincentmele, published 2026-12-30 05:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_j`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! The choice of `j`. Put `J = λ^10`, `a = ⌈J/2⌉`, `N = a + λ² ∈ [J/2, J]`, `P = ⌊y⌋^w ⌊x⌋ + 1 ∈ (x, x²]`,
`M = P^N`, `z = x^ι/2`, `T = ⌊1/ι⌋` and `j = ⌈4 log M / log z⌉`. Then `(J/2) log x ≤ log M ≤ 2 J log x`,
`log z ≥ ι log x / 2`, so `1 ≤ j ≤ 17 J/ι`, `4 j ≤ J²` (as `J ≥ λ ≥ 68/ι`) and `M^4 ≤ z^j`. With
`Q = j log³x (jT+1)^T`, `log Q ≤ Qb := (1/ι + 1)(log 34 - 2 log ι + 10 U) + 3 log log x` (`U` the upper bound
of `log λ`), so `log (32 Q^j) ≤ 4 + J (17/ι) Qb < J log x ≤ 2 log M` and
`log (16 (2Q)^j) < J log x / 1600 ≤ (J/2)(log x/400) ≤ a (log C - log J)`, given
`10 U ≤ log x/400` and `(17/ι)(1 + Qb) + 4 ≤ log x/1600` (lemma `core`). These two follow for large `y`
from `log x ≥ (5/2) y^{ιρ} · y^θ log y` and `y^{ιρ} → ∞` (lemma `poly` and the main proof). -/

namespace P246fSizesJ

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
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [sq_nonneg ι])
    rwa [Real.rpow_one] at this
  have hty : y ≤ t := by
    rw [ht]
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ w := pow_le_pow_right₀ (by linarith) (by exact_mod_cast hw1)
  have hα : 0 < 1 / 5 - 5 * ι := by linarith
  have hk5 : (5:ℝ) ≤ 1 / (1 / 5 - 5 * ι) := by rw [le_div_iff₀ hα]; linarith
  have hk6 : 1 / (1 / 5 - 5 * ι) ≤ (6:ℝ) := by rw [div_le_iff₀ hα]; linarith
  have ht0 : 0 < t := by linarith
  have ht2' : (2:ℝ) ≤ t := by linarith
  have hxt : t ^ (2:ℝ) ≤ x := by
    rw [hx]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_two] at hxt
  have htx : t + 1 ≤ x := by
    have := mul_le_mul_of_nonneg_right ht2' ht0.le
    linarith
  have hlogx : Real.log x = (1 / (1 / 5 - 5 * ι)) * (w * Real.log y) := by
    rw [hx, Real.log_rpow ht0, ht, Real.log_pow]
  have hwY : 0 ≤ (w:ℝ) * Real.log y := by positivity
  have h5 : 5 * (w * Real.log y) ≤ Real.log x := by
    rw [hlogx]; exact mul_le_mul_of_nonneg_right hk5 hwY
  have h6 : Real.log x ≤ 6 * (w * Real.log y) := by
    rw [hlogx]; exact mul_le_mul_of_nonneg_right hk6 hwY
  have hwwY : (w:ℝ) ≤ w * Real.log y := le_mul_of_one_le_right (by linarith) hY1
  have hAlx : A ≤ Real.log x := by linarith
  have hlx0 : 0 < Real.log x := by linarith
  have hll : Real.log (Real.log x) ≤ 2 * Real.log y := by
    have hm : (w:ℝ) * (6 * Real.log y) ≤ y * y :=
      mul_le_mul (le_trans hwA hAy) hYy (by linarith) (by linarith)
    have h1 : Real.log x ≤ y ^ 2 := by linarith
    calc Real.log (Real.log x) ≤ Real.log (y ^ 2) := Real.log_le_log hlx0 h1
      _ = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  exact ⟨hY1, hwA, hw2, by linarith, htx, by linarith, hlogx, h5, h6, hll, hAlx⟩


/-- The polynomial bound behind the second size condition. -/
private lemma poly {m c0 Z U LL : ℝ} (hm : 0 ≤ m) (hc0 : 0 ≤ c0) (hZ : 1 ≤ Z) (hU : 10 * U ≤ 7 + 300 * Z)
    (hLL : LL ≤ 2 * Z) :
    17 * m * (1 + ((m + 1) * (c0 + 10 * U) + 3 * LL)) + 4 ≤
      Z * (17 * m * (7 + (m + 1) * (c0 + 310)) + 4) := by
  have h1 : c0 + 10 * U ≤ (c0 + 310) * Z := by
    have := mul_le_mul_of_nonneg_left hZ hc0
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ m + 1 by linarith)
  have h3 : 1 + ((m + 1) * (c0 + 10 * U) + 3 * LL) ≤ Z * (7 + (m + 1) * (c0 + 310)) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 17 * m by linarith)
  linarith

set_option maxHeartbeats 1600000 in
/-- The four conditions on `j` other than `1 ≤ j`. -/
private lemma jpart {ι : ℝ} (hι : 0 < ι) (lam Cc J a j T : ℕ) {x U M r : ℝ}
    (hx0 : 0 < x) (hLx0 : 0 < Real.log x) (hx1 : 1 ≤ Real.log x)
    (hm : 1000 ≤ ι⁻¹) (hlogι : Real.log ι ≤ 0)
    (hlam : 68 * ι⁻¹ ≤ (lam:ℝ)) (hJlam : (lam:ℝ) ≤ J) (hJ0 : (0:ℝ) < J)
    (hlogJ : Real.log (J:ℝ) = 10 * Real.log lam) (hloglam0 : 0 ≤ Real.log (lam:ℝ))
    (hU : Real.log lam ≤ U) (hC : x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ))
    (hbig1 : 10 * U ≤ Real.log x / 400)
    (hbig2 : 17 * ι⁻¹ * (1 + ((ι⁻¹ + 1) * (Real.log 34 - 2 * Real.log ι + 10 * U) +
      3 * Real.log (Real.log x))) + 4 ≤ Real.log x / 1600)
    (ha1 : (J:ℝ) / 2 ≤ a) (hM0 : 0 < M) (hlogM1 : (J:ℝ) / 2 * Real.log x ≤ Real.log M)
    (hz0 : 0 < x ^ ι / 2) (hlz0 : 0 < Real.log (x ^ ι / 2))
    (hr4 : r * Real.log (x ^ ι / 2) = 4 * Real.log M) (hrj : r ≤ j)
    (hj1 : 1 ≤ j) (hjup : (j:ℝ) ≤ 17 * J * ι⁻¹) (hT : (T:ℝ) ≤ ι⁻¹) :
    4 * j ≤ J ^ 2 ∧ M ^ 4 ≤ (x ^ ι / 2) ^ j ∧
      32 * ((j : ℝ) * Real.log x ^ 3 * ((j * T + 1 : ℕ) : ℝ) ^ T) ^ j < M ^ 2 ∧
      16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * T + 1 : ℕ) : ℝ) ^ T) ^ j < ((Cc : ℝ) / J) ^ a := by
  have hι0 : ι ≠ 0 := hι.ne'
  have hιinv0 : 0 < ι⁻¹ := inv_pos.mpr hι
  have hl2 := Real.log_two_lt_d9
  norm_num at hl2
  have hl20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hU0 : 0 ≤ U := le_trans hloglam0 hU
  have hlam1 : (68000:ℝ) ≤ lam := by linarith
  have hJLx0 : 0 < (J:ℝ) * Real.log x := mul_pos hJ0 hLx0
  have hj0 : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have hjT1 : (1:ℝ) ≤ ((j * T + 1 : ℕ) : ℝ) := by
    push_cast
    have := mul_nonneg hj0.le hT0
    linarith
  have hjT2 : ((j * T + 1 : ℕ) : ℝ) ≤ 34 * J * ι⁻¹ ^ 2 := by
    push_cast
    have h1 : (j:ℝ) * T ≤ 17 * J * ι⁻¹ * ι⁻¹ := mul_le_mul hjup hT hT0 (by linarith)
    have h3 : (1:ℝ) ≤ 17 * J * ι⁻¹ ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
    linarith
  have hl17 : Real.log 17 ≤ Real.log 34 := Real.log_le_log (by norm_num) (by norm_num)
  have hl170 : 0 ≤ Real.log 17 := Real.log_nonneg (by norm_num)
  have hlogj : Real.log j ≤ Real.log 34 - 2 * Real.log ι + 10 * Real.log lam := by
    have h1 : Real.log j ≤ Real.log (17 * J * ι⁻¹) := Real.log_le_log hj0 hjup
    rw [Real.log_mul (mul_pos (by norm_num) hJ0).ne' hιinv0.ne', Real.log_mul (by norm_num) hJ0.ne',
      hlogJ, Real.log_inv] at h1
    linarith
  have hlogjT : Real.log ((j * T + 1 : ℕ) : ℝ) ≤ Real.log 34 - 2 * Real.log ι + 10 * Real.log lam := by
    have h1 := Real.log_le_log (by linarith) hjT2
    rw [Real.log_mul (mul_pos (by norm_num) hJ0).ne' (pow_pos hιinv0 2).ne',
      Real.log_mul (by norm_num) hJ0.ne', hlogJ, Real.log_pow, Real.log_inv] at h1
    simp only [Nat.cast_ofNat] at h1
    linarith
  have hLL0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hx1
  have hX1 : (1:ℝ) ≤ ((j * T + 1 : ℕ) : ℝ) ^ T := one_le_pow₀ hjT1
  have hL3 : (1:ℝ) ≤ Real.log x ^ 3 := one_le_pow₀ hx1
  have hjL : (1:ℝ) ≤ (j:ℝ) * Real.log x ^ 3 :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hj1) hL3
  have hQ1 : (1:ℝ) ≤ (j:ℝ) * Real.log x ^ 3 * ((j * T + 1 : ℕ) : ℝ) ^ T :=
    one_le_mul_of_one_le_of_one_le hjL hX1
  have hlogQ : Real.log ((j:ℝ) * Real.log x ^ 3 * ((j * T + 1 : ℕ) : ℝ) ^ T) =
      Real.log j + 3 * Real.log (Real.log x) + T * Real.log ((j * T + 1 : ℕ) : ℝ) := by
    rw [Real.log_mul (by linarith : (0:ℝ) < (j:ℝ) * Real.log x ^ 3).ne'
        (by linarith : (0:ℝ) < ((j * T + 1 : ℕ) : ℝ) ^ T).ne',
      Real.log_mul hj0.ne' (by linarith : (0:ℝ) < Real.log x ^ 3).ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hcU : 0 ≤ Real.log 34 - 2 * Real.log ι + 10 * U := by linarith
  have hlogQb : Real.log ((j:ℝ) * Real.log x ^ 3 * ((j * T + 1 : ℕ) : ℝ) ^ T) ≤
      (ι⁻¹ + 1) * (Real.log 34 - 2 * Real.log ι + 10 * U) + 3 * Real.log (Real.log x) := by
    rw [hlogQ]
    have hlX0 : 0 ≤ Real.log ((j * T + 1 : ℕ) : ℝ) := Real.log_nonneg hjT1
    have h1 : (T:ℝ) * Real.log ((j * T + 1 : ℕ) : ℝ) ≤ T * (Real.log 34 - 2 * Real.log ι + 10 * U) :=
      mul_le_mul_of_nonneg_left (by linarith) hT0
    have h2 : (T:ℝ) * (Real.log 34 - 2 * Real.log ι + 10 * U) ≤
        ι⁻¹ * (Real.log 34 - 2 * Real.log ι + 10 * U) := mul_le_mul_of_nonneg_right hT hcU
    linarith
  clear hlogQ hlogjT hlogj hjT2 hX1 hL3 hjL
  set Q := (j:ℝ) * Real.log x ^ 3 * ((j * T + 1 : ℕ) : ℝ) ^ T with hQdef
  set Qb := (ι⁻¹ + 1) * (Real.log 34 - 2 * Real.log ι + 10 * U) + 3 * Real.log (Real.log x)
    with hQb
  have e2 : 2 * (j:ℝ) * Real.log x ^ 3 * ((j * T + 1 : ℕ) : ℝ) ^ T = 2 * Q := by
    rw [hQdef]; ring
  have hQ0 : 0 < Q := by linarith
  have hQb0 : 0 ≤ Qb := le_trans (Real.log_nonneg hQ1) hlogQb
  have hjQ : (j:ℝ) * Real.log Q ≤ 17 * J * ι⁻¹ * Qb :=
    mul_le_mul hjup hlogQb (Real.log_nonneg hQ1) (by linarith)
  have hJb : (J:ℝ) * (17 * ι⁻¹ * (1 + Qb)) ≤ J * (Real.log x / 1600 - 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hJ0.le
  have hJ1 : (1:ℝ) ≤ J := by linarith
  clear hQdef hQb hlogQb hcU hbig2 hjT1 hT hT0 hl17 hl170 hLL0 hlogι hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 4 j ≤ J²
    have h2 := mul_le_mul_of_nonneg_left (show 68 * ι⁻¹ ≤ (J:ℝ) by linarith) hJ0.le
    have : ((4 * j : ℕ) : ℝ) ≤ ((J ^ 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  · -- M^4 ≤ z^j
    have key : Real.log ((M:ℝ) ^ 4) ≤ Real.log ((x ^ ι / 2) ^ j) := by
      rw [Real.log_pow, Real.log_pow]
      simp only [Nat.cast_ofNat]
      linarith [mul_le_mul_of_nonneg_right hrj hlz0.le]
    exact (Real.log_le_log_iff (pow_pos hM0 4) (pow_pos hz0 j)).mp key
  · -- 32 Q^j < M²
    have hl32 : Real.log 32 < 4 := by
      have : Real.log 32 = 5 * Real.log 2 := by
        rw [show (32:ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have key : Real.log (32 * Q ^ j) < Real.log ((M:ℝ) ^ 2) := by
      rw [Real.log_mul (by norm_num) (pow_pos hQ0 j).ne', Real.log_pow, Real.log_pow]
      simp only [Nat.cast_ofNat]
      linarith
    exact (Real.log_lt_log_iff (mul_pos (by norm_num) (pow_pos hQ0 j)) (pow_pos hM0 2)).mp key
  · -- 16 (2Q)^j < (C/J)^a
    rw [e2]
    have hCc0 : (0:ℝ) < Cc := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hC
    have hlogC : Real.log x / 200 ≤ Real.log Cc := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hC
      rw [Real.log_rpow hx0] at this
      linarith
    have hCJ : 0 < (Cc:ℝ) / J := div_pos hCc0 hJ0
    have hl16 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have hd : Real.log x / 400 ≤ Real.log Cc - 10 * Real.log lam := by linarith
    have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hd ha0
    have h2 := mul_le_mul_of_nonneg_right ha1 (show (0:ℝ) ≤ Real.log x / 400 by linarith)
    have h3 : (j:ℝ) * Real.log 2 ≤ 17 * J * ι⁻¹ := by
      have := mul_le_mul hjup (show Real.log 2 ≤ 1 by linarith) hl20.le (by linarith)
      linarith
    have key : Real.log (16 * (2 * Q) ^ j) < Real.log (((Cc:ℝ) / J) ^ a) := by
      rw [Real.log_mul (by norm_num) (pow_pos (by linarith) j).ne', Real.log_pow, Real.log_pow,
        Real.log_mul two_ne_zero hQ0.ne', Real.log_div hCc0.ne' hJ0.ne', hlogJ]
      linarith
    exact (Real.log_lt_log_iff (mul_pos (by norm_num) (pow_pos (by linarith) j))
      (pow_pos hCJ a)).mp key


set_option maxHeartbeats 1600000 in
/-- The choice of `j`, from the size conditions. -/
private lemma core {ι : ℝ} (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (lam Cc P : ℕ) {x U : ℝ}
    (hx0 : 0 < x) (hx1 : 1 ≤ Real.log x) (hP1 : x < (P:ℝ)) (hP2 : (P:ℝ) ≤ x ^ 2)
    (hlam : 68 * ι⁻¹ ≤ (lam:ℝ)) (hU : Real.log lam ≤ U) (hC : x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ))
    (hz : 2 * Real.log 2 ≤ ι * Real.log x) (hbig1 : 10 * U ≤ Real.log x / 400)
    (hbig2 : 17 * ι⁻¹ * (1 + ((ι⁻¹ + 1) * (Real.log 34 - 2 * Real.log ι + 10 * U) +
      3 * Real.log (Real.log x))) + 4 ≤ Real.log x / 1600) :
    ∃ j : ℕ, 1 ≤ j ∧ 4 * j ≤ (lam ^ 10) ^ 2 ∧
      ((P ^ (⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2) : ℕ) : ℝ) ^ 4 ≤ (x ^ ι / 2) ^ j ∧
      32 * ((j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j <
        ((P ^ (⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2) : ℕ) : ℝ) ^ 2 ∧
      16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j <
        ((Cc : ℝ) / (lam ^ 10 : ℕ)) ^ ⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ := by
  have hι0 : ι ≠ 0 := hι.ne'
  have hιinv0 : 0 < ι⁻¹ := inv_pos.mpr hι
  have hιι : ι * ι⁻¹ = 1 := mul_inv_cancel₀ hι0
  have hLx0 : 0 < Real.log x := by linarith
  have hl2 := Real.log_two_lt_d9
  norm_num at hl2
  have hl20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm : (1000:ℝ) ≤ ι⁻¹ := by
    have : (1000:ℝ) ≤ 1 / ι := by rw [le_div_iff₀ hι]; linarith
    rwa [one_div] at this
  have hlogι : Real.log ι ≤ 0 := Real.log_nonpos hι.le (by linarith)
  -- λ and J = λ^10
  have hlam1 : (68000:ℝ) ≤ lam := by linarith
  have hloglam0 : 0 ≤ Real.log (lam:ℝ) := Real.log_nonneg (by linarith)
  have hU0 : 0 ≤ U := le_trans hloglam0 hU
  set J := lam ^ 10 with hJ
  have hJR : (J:ℝ) = (lam:ℝ) ^ 10 := by rw [hJ]; push_cast; ring
  have hJlam : (lam:ℝ) ≤ J := by rw [hJR]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hJ0 : (0:ℝ) < J := by linarith
  have hlogJ : Real.log (J:ℝ) = 10 * Real.log lam := by rw [hJR, Real.log_pow]; push_cast; ring
  -- a = ⌈J/2⌉ and N = a + λ²
  set a := ⌈(J:ℝ) / 2⌉₊ with ha
  have ha1 : (J:ℝ) / 2 ≤ a := Nat.le_ceil _
  have ha2 : (a:ℝ) < J / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsq0 := sq_nonneg (lam:ℝ)
  have hNJ : (a:ℝ) + (lam:ℝ) ^ 2 ≤ J := by
    have h8 : (256:ℝ) ≤ (lam:ℝ) ^ 8 := by
      have := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ lam by linarith) 8
      norm_num at this
      linarith
    have h1 := mul_le_mul_of_nonneg_right h8 hsq0
    have hsq : (4:ℝ) ≤ (lam:ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ lam by linarith) 2
      norm_num at this
      linarith
    rw [hJR] at ha2 ⊢
    linarith
  set N := a + lam ^ 2 with hN
  have hNR : (N:ℝ) = a + (lam:ℝ) ^ 2 := by rw [hN]; push_cast; ring
  -- P and M = P^N
  have hP0 : (0:ℝ) < P := by linarith
  have hlogP1 : Real.log x < Real.log P := Real.log_lt_log hx0 hP1
  have hlogP2 : Real.log P ≤ 2 * Real.log x := by
    have := Real.log_le_log hP0 hP2
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  set M := P ^ N with hM
  have hMR : (M:ℝ) = (P:ℝ) ^ N := by rw [hM]; push_cast; ring
  have hM0 : (0:ℝ) < M := by rw [hMR]; exact pow_pos hP0 N
  have hlogM : Real.log (M:ℝ) = N * Real.log P := by rw [hMR, Real.log_pow]
  have hlogM1 : (J:ℝ) / 2 * Real.log x ≤ Real.log M := by
    rw [hlogM]
    exact mul_le_mul (by linarith) hlogP1.le hLx0.le (by positivity)
  have hlogM2 : Real.log M ≤ 2 * J * Real.log x := by
    rw [hlogM]
    have := mul_le_mul (show (N:ℝ) ≤ J by linarith) hlogP2 (by linarith) hJ0.le
    linarith
  -- z = x^ι/2
  have hxι : 0 < x ^ ι := Real.rpow_pos_of_pos hx0 ι
  have hz0 : 0 < x ^ ι / 2 := div_pos hxι two_pos
  have hlogz : Real.log (x ^ ι / 2) = ι * Real.log x - Real.log 2 := by
    rw [Real.log_div hxι.ne' two_ne_zero, Real.log_rpow hx0]
  have hlz1 : ι * Real.log x / 2 ≤ Real.log (x ^ ι / 2) := by linarith
  have hlz0 : 0 < Real.log (x ^ ι / 2) := by linarith
  have hlzne : Real.log (x ^ ι / 2) ≠ 0 := hlz0.ne'
  -- r and j
  have hJLx0 : 0 < (J:ℝ) * Real.log x := mul_pos hJ0 hLx0
  have hlogM0 : 0 < Real.log M := by linarith
  have hJι : (0:ℝ) ≤ J * ι⁻¹ := mul_nonneg hJ0.le hιinv0.le
  set r := 4 * Real.log M / Real.log (x ^ ι / 2) with hr
  have hr0 : 0 < r := div_pos (by linarith) hlz0
  have hrup : r ≤ 16 * J * ι⁻¹ := by
    rw [hr, div_le_iff₀ hlz0]
    have h1 : 16 * (J:ℝ) * ι⁻¹ * (ι * Real.log x / 2) = 8 * J * Real.log x := by
      rw [show 16 * (J:ℝ) * ι⁻¹ * (ι * Real.log x / 2) = 8 * J * Real.log x * (ι * ι⁻¹) by ring,
        hιι, mul_one]
    have h2 := mul_le_mul_of_nonneg_left hlz1 (show (0:ℝ) ≤ 16 * J * ι⁻¹ by linarith)
    linarith
  have hr4 : r * Real.log (x ^ ι / 2) = 4 * Real.log M := by rw [hr]; field_simp
  have hrj : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
  have hjr : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0.le
  clear hP1 hP2 hz hJR ha2 hsq0 hNJ hNR hlogP1 hlogP2 hMR hlogM hlogM2 hxι hlogz hlz1 hlzne
    hlogM0 hJι hJ ha hN hM
  refine ⟨⌈r⌉₊, ?_⟩
  generalize ⌈r⌉₊ = j at hrj hjr ⊢
  have hj0 : (0:ℝ) < j := lt_of_lt_of_le hr0 hrj
  have hj1 : 1 ≤ j := by
    have : 0 < j := by exact_mod_cast hj0
    omega
  have hjup : (j:ℝ) ≤ 17 * J * ι⁻¹ := by
    have h1 : (1:ℝ) ≤ J * ι⁻¹ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    linarith
  clear hrup hjr hr0
  have hT : ((⌊1 / ι⌋₊ : ℕ) : ℝ) ≤ ι⁻¹ := (Nat.floor_le (one_div_pos.mpr hι).le).trans_eq (one_div ι)
  exact ⟨hj1, P246fSizesJ.jpart hι lam Cc J a j ⌊1 / ι⌋₊ hx0 hLx0 hx1 hm hlogι hlam hJlam hJ0 hlogJ
    hloglam0 hU hC hbig1 hbig2 ha1 hM0 hlogM1 hz0 hlz0 hr4 hrj hj1 hjup hT⟩

end P246fSizesJ

set_option maxHeartbeats 1600000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_j (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam Cc : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
        Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
        x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ) →
        ∃ j : ℕ, 1 ≤ j ∧ 4 * j ≤ (lam ^ 10) ^ 2 ∧ (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) ^ (⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2) : ℕ) : ℝ) ^ 4 ≤ (x ^ ι / 2) ^ j ∧
          32 * ((j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j < (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) ^ (⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2) : ℕ) : ℝ) ^ 2 ∧
          16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j <
            ((Cc : ℝ) / (lam ^ 10 : ℕ)) ^ ⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ := by
  have hθ : (0:ℝ) < 1 / 6 - 2 * ι := by linarith
  have hιρ : (0:ℝ) < ι * (1 / 18 - 3 * ι) := mul_pos hι (by linarith)
  have hθ'pos : (0:ℝ) < 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) := by linarith
  have e1 := Filter.eventually_ge_atTop (16:ℝ)
  have e2 := Filter.eventually_ge_atTop (68 * ι⁻¹)
  have e3 := (tendsto_rpow_atTop hθ'pos).eventually_ge_atTop 30
  have e4 := P246fSizesJ.ev_logpow 1 one_pos 6
  have e5 := P246fSizesJ.ev_logpow 21 hθ 14
  have e6 := (tendsto_rpow_atTop hιρ).eventually_ge_atTop 1000000
  have e7 := (tendsto_rpow_atTop hιρ).eventually_ge_atTop
    (640 * (17 * ι⁻¹ * (7 + (ι⁻¹ + 1) * (Real.log 34 - 2 * Real.log ι + 310)) + 4))
  have e8 := Real.tendsto_log_atTop.eventually_ge_atTop ι⁻¹
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and e8)))))))
  refine ⟨y₀, fun y hy w t x hw ht hx lam Cc H1 H2 hC => ?_⟩
  obtain ⟨h16, hy68, hA30, hYy, hS14, hE6, hEK, hYι⟩ := hy₀ y hy
  clear e1 e2 e3 e4 e5 e6 e7 e8 hy₀
  rw [pow_one, Real.rpow_one] at hYy
  obtain ⟨hY1, hwA, hw2, ht2, htx, hyx, hlogx, h5, h6, hll, hAlx⟩ :=
    P246fSizesJ.scale hι hι' h16 hw ht hx hA30 hYy
  have hy0 : 0 < y := by linarith
  have hY0 : 0 < Real.log y := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ Real.log x := by linarith
  have hw1 : (1:ℝ) ≤ w := by linarith
  -- λ ≥ y² ≥ 68/ι
  have hG : 2 * Real.log y ≤ y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hY0 20))]
    have : 2 * Real.log y * (7 * Real.log y ^ 20) = 14 * Real.log y ^ 21 := by ring
    linarith
  have hlamY : 2 * Real.log y ≤ Real.log lam := le_trans hG H1
  have hlam0 : (0:ℝ) < lam := by
    by_contra h0
    push Not at h0
    have h00 : (lam:ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [h00, Real.log_zero] at hlamY
    linarith
  have hlamy : y ^ 2 ≤ (lam:ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hlam0, Real.log_pow]
    push_cast
    linarith
  have hyy2 : y ≤ y ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ y by linarith) hy0.le
    linarith
  have hlam : 68 * ι⁻¹ ≤ (lam:ℝ) := by linarith
  -- P = ⌊y⌋^w ⌊x⌋ + 1
  have hP1 : x < (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ)) : ℝ) := by
    push_cast
    have hfy : (1:ℝ) ≤ ⌊y⌋₊ := by
      have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact_mod_cast this
    have h1 : (1:ℝ) ≤ (⌊y⌋₊ : ℝ) ^ w := one_le_pow₀ hfy
    have h2 : (⌊x⌋₊ : ℝ) ≤ (⌊y⌋₊ : ℝ) ^ w * ⌊x⌋₊ := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
    have h3 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    linarith
  have hP2 : (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ)) : ℝ) ≤ x ^ 2 := by
    push_cast
    have h1 : (⌊y⌋₊ : ℝ) ^ w ≤ t := by
      rw [ht]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hy0.le) w
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have h3 : (⌊y⌋₊ : ℝ) ^ w * ⌊x⌋₊ ≤ t * x := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)
    linarith [mul_le_mul_of_nonneg_right htx hx0.le]
  -- the size conditions
  have hS1 : 1 ≤ y ^ (1 / 6 - 2 * ι) := Real.one_le_rpow (by linarith) hθ.le
  have hAeq : y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) =
      y ^ (1 / 6 - 2 * ι) * y ^ (ι * (1 / 18 - 3 * ι)) := Real.rpow_add hy0 _ _
  have hZ1 : 1 ≤ y ^ (1 / 6 - 2 * ι) * Real.log y := one_le_mul_of_one_le_of_one_le hS1 hY1
  have hYZ : Real.log y ≤ y ^ (1 / 6 - 2 * ι) * Real.log y := le_mul_of_one_le_left hY0.le hS1
  have hLxE : 5 / 2 * (y ^ (ι * (1 / 18 - 3 * ι)) * (y ^ (1 / 6 - 2 * ι) * Real.log y)) ≤
      Real.log x := by
    have := mul_le_mul_of_nonneg_right hw2 hY0.le
    rw [hAeq] at this
    linarith
  have hl2 := Real.log_two_lt_d9
  norm_num at hl2
  have hm : (1000:ℝ) ≤ ι⁻¹ := by
    have : (1000:ℝ) ≤ 1 / ι := by rw [le_div_iff₀ hι]; linarith
    rwa [one_div] at this
  have hlogι : Real.log ι ≤ 0 := Real.log_nonpos hι.le (by linarith)
  have hl34 : 0 ≤ Real.log 34 := Real.log_nonneg (by norm_num)
  have hpoly := P246fSizesJ.poly (m := ι⁻¹) (c0 := Real.log 34 - 2 * Real.log ι)
    (Z := y ^ (1 / 6 - 2 * ι) * Real.log y) (U := Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y)
    (LL := Real.log (Real.log x)) (by linarith) (by linarith) hZ1 (by linarith) (by linarith)
  have hEZ := mul_le_mul_of_nonneg_right hEK
    (show (0:ℝ) ≤ y ^ (1 / 6 - 2 * ι) * Real.log y by linarith)
  have hEZ6 := mul_le_mul_of_nonneg_right hE6
    (show (0:ℝ) ≤ y ^ (1 / 6 - 2 * ι) * Real.log y by linarith)
  have hz : 2 * Real.log 2 ≤ ι * Real.log x := by
    have h1 : 1 ≤ ι * Real.log y := by
      have := mul_le_mul_of_nonneg_left hYι hι.le
      rwa [mul_inv_cancel₀ hι.ne'] at this
    have h2 : 5 * Real.log y ≤ Real.log x := by
      have := mul_le_mul_of_nonneg_right hw1 hY0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hι.le
    linarith
  clear hS14 hw hx ht hlogx hG H1 hAeq hwA hw2 hyx h6 hAlx
  exact P246fSizesJ.core hι hι' lam Cc (⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) hx0 hx1 hP1 hP2 hlam H2 hC hz
    (by linarith) (by linarith)
