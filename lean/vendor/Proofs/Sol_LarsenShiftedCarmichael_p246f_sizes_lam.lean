/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_sizes_lam`, Prove2Me theorem 939ea51e-76cf-5a17-aaaf-6b3936d2b4c9
  https://prove2.me/theorems/939ea51e-76cf-5a17-aaaf-6b3936d2b4c9
Submission 6287bea2-3c56-486f-9712-51d8512a302d by vincentmele,
  submitted 2026-12-30 05:25 UTC, accepted 2026-12-30 05:28 UTC.
Statement by vincentmele, published 2026-12-30 05:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_lam`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! The conditions on `λ, L, C`. With `S = y^θ`, `A = y^θ' = S·y^{ιρ}`, `w ≥ A/2`, `log x ≤ 6 w log y`:
* `log λ ≥ y^θ/(7 log^20 y) ≥ 2 log y`, so `λ ≥ y² ≥ 2`, which gives `λ ≥ 2`, `ℓ₀(2 + log L + log ℓ₀) ≤ λ`
  (as `log L ≤ y^{θ+ρ} ≤ y`), `⌈λ^10/2⌉ + λ² ≤ λ^10`, `l₀ ≤ λ`, `4 ℓ₀ log L ≤ λ`;
* the base `B = (y^{θ+ρ}/log^21 y)/w` is at least `y^{1/25}` (as `w ≤ A`, `log^21 y ≤ y^{1/100}` and
  `1/25 + θ' + 1/100 ≤ θ + ρ`), so `w log y / 25 ≤ log B^w ≤ log C + log(log x log log x) ≤ log C + 4 log y`;
* with `w log y ≥ 500000 · y^θ log y` (as `y^{ιρ} ≥ 10^6`) and `log λ ≤ log 2 + 30 y^θ log y`, this gives
  `10 log λ`, `log x/200 + log(2n)`, `2 log(H+1) + 40 log λ` all below `log C`;
* finally `C(C, n) ≥ (C+1-n)^n/n! ≥ (C/2)^n/n^n = (C/(2n))^n ≥ x`, since `n (log C - log 2n) ≥ 200 · log x/200`. -/

namespace P246fSizesLam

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


/-- The base of the lower bound for `C` is at least `y^{1/25}`. -/
private lemma base_ge {ι : ℝ} (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) {y : ℝ} (hy : 1 ≤ y) {w : ℕ}
    (hw1 : (1:ℝ) ≤ w) (hwA : (w : ℝ) ≤ y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)))
    (hY0 : 0 < Real.log y) (hY : 1 * Real.log y ^ 21 ≤ y ^ ((1:ℝ) / 100)) :
    y ^ ((1:ℝ) / 25) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21 / w := by
  have hy0 : 0 < y := by linarith
  rw [div_div, le_div_iff₀ (mul_pos (pow_pos hY0 21) (by linarith))]
  have h1 : y ^ ((1:ℝ) / 25) * y ^ ((1:ℝ) / 100) * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ≤
      y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) := by
    rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
    exact Real.rpow_le_rpow_of_exponent_le hy (by nlinarith [sq_nonneg ι])
  have h2 : Real.log y ^ 21 * (w:ℝ) ≤
      y ^ ((1:ℝ) / 100) * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) :=
    mul_le_mul (by linarith) hwA (by linarith) (Real.rpow_pos_of_pos hy0 _).le
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hy0 ((1:ℝ) / 25)).le
  calc y ^ ((1:ℝ) / 25) * (Real.log y ^ 21 * w)
      ≤ y ^ ((1:ℝ) / 25) * (y ^ ((1:ℝ) / 100) * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))) := h3
    _ = y ^ ((1:ℝ) / 25) * y ^ ((1:ℝ) / 100) * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) := by ring
    _ ≤ _ := h1


/-- The conclusions, from the bounds on `log λ`, `log L`, `log C` obtained in the main proof. -/
private lemma finish (ℓ₀ n Hmax l₀ lam L Cc : ℕ) (hℓ₀ : 0 < ℓ₀) (hn : 200 ≤ n) {y x S V : ℝ}
    (hy1 : 1 ≤ y) (hyl : 4 * (ℓ₀:ℝ) + 4 + l₀ ≤ y) (hx0 : 0 < x) (hlx0 : 0 < Real.log x)
    (hlam2 : 2 ≤ lam) (hlamy : y ^ 2 ≤ (lam:ℝ)) (hV : V ≤ y) (H3 : Real.log (L:ℝ) ≤ V) (H4 : 1 ≤ L)
    (H2 : Real.log lam ≤ Real.log 2 + 30 * S * Real.log y) (hCc0 : (0:ℝ) < Cc)
    (hg : Real.log x / 200 + Real.log (2 * (n:ℝ)) ≤ Real.log Cc)
    (hh : 2 * Real.log ((Hmax:ℝ) + 1) + 40 * (Real.log 2 + 30 * S * Real.log y) < Real.log Cc) :
    2 ≤ lam ∧ ((lam * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * ℓ₀ : ℕ) : ℝ)) ≤ (lam : ℝ) ^ 2 ∧
      ⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2 ≤ lam ^ 10 ∧ l₀ ≤ lam ∧
      Real.log (L : ℝ) ≤ (lam : ℝ) / (4 * ℓ₀) ∧ lam ^ 10 ≤ Cc ∧ x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ) ∧
      Hmax ^ 2 * (lam ^ 10) ^ 4 < Cc ∧ n ≤ Cc ∧ x ≤ (Cc.choose n : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hl2R : (2:ℝ) ≤ lam := by exact_mod_cast hlam2
  have hlam0 : (0:ℝ) < lam := by linarith
  have hyy2 : y ≤ y ^ 2 := by
    have := mul_le_mul_of_nonneg_left hy1 hy0.le
    linarith
  have hlH : 0 ≤ Real.log ((Hmax:ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg Hmax : (0:ℝ) ≤ Hmax)])
  have hnR : (200:ℝ) ≤ n := by exact_mod_cast hn
  have hl2n : 0 ≤ Real.log (2 * (n:ℝ)) := Real.log_nonneg (by linarith)
  set J := lam ^ 10 with hJ
  have hJR : (J:ℝ) = (lam:ℝ) ^ 10 := by rw [hJ]; push_cast; ring
  have hJ0 : (0:ℝ) < J := by rw [hJR]; positivity
  have hlogJ : Real.log (J:ℝ) = 10 * Real.log lam := by rw [hJR, Real.log_pow]; push_cast; ring
  refine ⟨hlam2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- λ ℓ₀ (2 + log (L ℓ₀)) ≤ λ²
    have hL0 : (0:ℝ) < L := by have : (1:ℝ) ≤ L := by exact_mod_cast H4
                               linarith
    have hℓ0 : (0:ℝ) < ℓ₀ := by exact_mod_cast hℓ₀
    push_cast
    rw [Real.log_mul hL0.ne' hℓ0.ne']
    have hlogℓ : Real.log ℓ₀ ≤ ℓ₀ := Real.log_le_self hℓ0.le
    have h1 : (ℓ₀:ℝ) * (2 + (Real.log L + Real.log ℓ₀)) ≤ ℓ₀ * (2 * y) :=
      mul_le_mul_of_nonneg_left (by linarith) hℓ0.le
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (ℓ₀:ℝ) ≤ y by linarith) hy0.le
    have h3 : (ℓ₀:ℝ) * (2 + (Real.log L + Real.log ℓ₀)) ≤ lam := by linarith
    linarith [mul_le_mul_of_nonneg_left h3 hlam0.le]
  · -- ⌈λ^10/2⌉ + λ² ≤ λ^10
    have hc1 : (⌈(J:ℝ) / 2⌉₊ : ℝ) < (J:ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h8 : (256:ℝ) ≤ (lam:ℝ) ^ 8 := by
      have := pow_le_pow_left₀ (by norm_num) hl2R 8
      norm_num at this
      linarith
    have hsq : (4:ℝ) ≤ (lam:ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hl2R 2
      norm_num at this
      linarith
    have key : (((⌈(J:ℝ) / 2⌉₊ + lam ^ 2 : ℕ)) : ℝ) < (J:ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_right h8 (show (0:ℝ) ≤ (lam:ℝ) ^ 2 by positivity)
      rw [hJR] at hc1 ⊢
      linarith
    exact (Nat.cast_lt.mp key).le
  · -- l₀ ≤ λ
    have : (l₀:ℝ) ≤ lam := by linarith
    exact_mod_cast this
  · -- log L ≤ λ / (4 ℓ₀)
    have hℓ0 : (0:ℝ) < ℓ₀ := by exact_mod_cast hℓ₀
    rw [le_div_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_right (le_trans H3 hV) (show (0:ℝ) ≤ 4 * ℓ₀ by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 4 * (ℓ₀:ℝ) ≤ y by linarith) hy0.le
    linarith
  · -- λ^10 ≤ C
    have : (J:ℝ) ≤ Cc := by
      rw [← Real.log_le_log_iff hJ0 hCc0, hlogJ]
      linarith
    exact_mod_cast this
  · -- x^(1/200) ≤ C
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) hCc0, Real.log_rpow hx0]
    linarith
  · -- H² λ^40 < C
    have hH0 : (0:ℝ) < (Hmax:ℝ) + 1 := by positivity
    have hpos : (0:ℝ) < ((Hmax:ℝ) + 1) ^ 2 * (J:ℝ) ^ 4 := mul_pos (pow_pos hH0 2) (pow_pos hJ0 4)
    have h1 : ((Hmax:ℝ) + 1) ^ 2 * (J:ℝ) ^ 4 < Cc := by
      rw [← Real.log_lt_log_iff hpos hCc0, Real.log_mul (pow_pos hH0 2).ne' (pow_pos hJ0 4).ne',
        Real.log_pow, Real.log_pow, hlogJ]
      push_cast
      linarith
    have h2 : (Hmax:ℝ) ^ 2 * (J:ℝ) ^ 4 ≤ ((Hmax:ℝ) + 1) ^ 2 * (J:ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2)
        (pow_pos hJ0 4).le
    have : ((Hmax ^ 2 * J ^ 4 : ℕ) : ℝ) < Cc := by push_cast; linarith
    exact_mod_cast this
  · -- n ≤ C
    have hn0 : (0:ℝ) < n := by linarith
    have : (n:ℝ) ≤ Cc := by
      rw [← Real.log_le_log_iff hn0 hCc0]
      have : Real.log n ≤ Real.log (2 * n) := Real.log_le_log hn0 (by linarith)
      have : 0 ≤ Real.log x / 200 := by positivity
      linarith
    exact_mod_cast this
  · -- x ≤ C(C, n)
    have hn0 : (0:ℝ) < n := by linarith
    have h2n : 0 < 2 * (n:ℝ) := by linarith
    have hlx200 : 0 ≤ Real.log x / 200 := by positivity
    have hCn : 2 * (n:ℝ) ≤ Cc := by
      rw [← Real.log_le_log_iff h2n hCc0]
      linarith
    have hq0 : 0 < (Cc:ℝ) / (2 * n) := div_pos hCc0 h2n
    have hx1 : x ≤ ((Cc:ℝ) / (2 * n)) ^ n := by
      rw [← Real.log_le_log_iff hx0 (pow_pos hq0 n), Real.log_pow, Real.log_div hCc0.ne' h2n.ne']
      have hd : Real.log x / 200 ≤ Real.log Cc - Real.log (2 * n) := by linarith
      have : (200:ℝ) * (Real.log x / 200) ≤ n * (Real.log Cc - Real.log (2 * n)) :=
        mul_le_mul hnR hd hlx200 (by linarith)
      linarith
    have hfac : ((Nat.factorial n : ℕ) : ℝ) ≤ (n:ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hfac0 : (0:ℝ) < (Nat.factorial n : ℕ) := by exact_mod_cast Nat.factorial_pos n
    have hnC : n ≤ Cc := by
      have : (n:ℝ) ≤ Cc := by linarith
      exact_mod_cast this
    have hsub : (Cc:ℝ) / 2 ≤ ((Cc + 1 - n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    have hch := Nat.pow_le_choose (α := ℝ) n Cc
    calc x ≤ ((Cc:ℝ) / (2 * n)) ^ n := hx1
      _ = ((Cc:ℝ) / 2) ^ n / (n:ℝ) ^ n := by rw [← div_pow]; congr 1; ring
      _ ≤ ((Cc:ℝ) / 2) ^ n / ((Nat.factorial n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hfac0 hfac
      _ ≤ ((Cc + 1 - n : ℕ) : ℝ) ^ n / ((Nat.factorial n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsub n) hfac0.le
      _ ≤ (Cc.choose n : ℝ) := hch


end P246fSizesLam

set_option maxHeartbeats 1600000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_lam (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ n Hmax l₀ : ℕ)
    (hℓ₀ : 0 < ℓ₀) (hn : 200 ≤ n) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam L Cc : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
        Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
        Real.log (L : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) → 1 ≤ L →
        ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (Cc : ℝ) * (Real.log x * Real.log (Real.log x)) →
        2 ≤ lam ∧ ((lam * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * ℓ₀ : ℕ) : ℝ)) ≤ (lam : ℝ) ^ 2 ∧
        ⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2 ≤ lam ^ 10 ∧ l₀ ≤ lam ∧
        Real.log (L : ℝ) ≤ (lam : ℝ) / (4 * ℓ₀) ∧ lam ^ 10 ≤ Cc ∧ x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ) ∧
        Hmax ^ 2 * (lam ^ 10) ^ 4 < Cc ∧ n ≤ Cc ∧ x ≤ (Cc.choose n : ℝ) := by
  have hθ : (0:ℝ) < 1 / 6 - 2 * ι := by linarith
  have hιρ : (0:ℝ) < ι * (1 / 18 - 3 * ι) := mul_pos hι (by linarith)
  have hθ'pos : (0:ℝ) < 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) := by linarith
  have hev := ((Filter.eventually_ge_atTop (16:ℝ)).and
    (Filter.eventually_ge_atTop ((4 * ℓ₀ + 4 + l₀ : ℕ) : ℝ))).and
    (((tendsto_rpow_atTop hθ'pos).eventually_ge_atTop 30).and
    ((P246fSizesLam.ev_logpow 1 one_pos 6).and
    ((P246fSizesLam.ev_logpow 21 hθ 14).and
    ((P246fSizesLam.ev_logpow 21 (show (0:ℝ) < 1 / 100 by norm_num) 1).and
    (((tendsto_rpow_atTop hιρ).eventually_ge_atTop 1000000).and
    (Real.tendsto_log_atTop.eventually_ge_atTop
      (40 + 2 * Real.log ((Hmax:ℝ) + 1) + Real.log (2 * (n:ℝ)))))))))
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨y₀, fun y hy w t x hw ht hx lam L Cc H1 H2 H3 H4 H5 => ?_⟩
  obtain ⟨⟨h16, hyl⟩, hA30, hYy, hS14, hY100, hE6, hYC⟩ := hy₀ y hy
  rw [pow_one, Real.rpow_one] at hYy
  obtain ⟨hY1, hwA, hw2, ht2, htx, hyx, hlogx, h5, h6, hll, hAlx⟩ :=
    P246fSizesLam.scale hι hι' h16 hw ht hx hA30 hYy
  push_cast at hyl
  have hy0 : 0 < y := by linarith
  have hY0 : 0 < Real.log y := by linarith
  have hx0 : 0 < x := by linarith
  have hlx0 : 0 < Real.log x := by linarith
  have hw1 : (1:ℝ) ≤ w := by linarith
  have hS1 : 1 ≤ y ^ (1 / 6 - 2 * ι) := Real.one_le_rpow (by linarith) hθ.le
  have hAeq : y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) =
      y ^ (1 / 6 - 2 * ι) * y ^ (ι * (1 / 18 - 3 * ι)) := Real.rpow_add hy0 _ _
  have hP1 : 500000 * (y ^ (1 / 6 - 2 * ι) * Real.log y) ≤ (w:ℝ) * Real.log y := by
    have h1 : 500000 * y ^ (1 / 6 - 2 * ι) ≤ (w:ℝ) := by
      have := mul_le_mul_of_nonneg_left hE6 (show (0:ℝ) ≤ y ^ (1 / 6 - 2 * ι) by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right h1 hY0.le
    linarith
  have hP2 : Real.log y ≤ y ^ (1 / 6 - 2 * ι) * Real.log y := le_mul_of_one_le_left hY0.le hS1
  -- λ is large
  have hG : 2 * Real.log y ≤ y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hY0 20))]
    have : 2 * Real.log y * (7 * Real.log y ^ 20) = 14 * Real.log y ^ 21 := by ring
    linarith
  have hlamY : 2 * Real.log y ≤ Real.log lam := le_trans hG H1
  have hlam2 : 2 ≤ lam := by
    by_contra h
    have h1 : lam ≤ 1 := by omega
    have h' : (lam:ℝ) ≤ 1 := by exact_mod_cast h1
    have := Real.log_nonpos (Nat.cast_nonneg _) h'
    linarith
  have hl2R : (2:ℝ) ≤ lam := by exact_mod_cast hlam2
  have hlam0 : (0:ℝ) < lam := by linarith
  have hlamy : y ^ 2 ≤ (lam:ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hlam0, Real.log_pow]
    push_cast
    linarith
  have hV : y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) ≤ y := by
    have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ y by linarith)
      (show 1 / 6 - 2 * ι + (1 / 18 - 3 * ι) ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  -- C is large
  have hB := P246fSizesLam.base_ge hι hι' (by linarith) hw1 hwA hY0 hY100
  have hB0 : 0 < y ^ ((1:ℝ) / 25) := Real.rpow_pos_of_pos hy0 _
  have hlogB : Real.log y / 25 ≤
      Real.log (y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21 / w) := by
    have := Real.log_le_log hB0 hB
    rw [Real.log_rpow hy0] at this
    linarith
  have hR0 : 0 < (y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21 / w) ^ w :=
    pow_pos (by linarith) w
  have hD0 : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hD : 0 < Real.log x * Real.log (Real.log x) := mul_pos hlx0 hD0
  have hCc0 : (0:ℝ) < Cc := by
    by_contra h
    push Not at h
    have h0 : (Cc:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, zero_mul] at H5
    linarith
  have hlogC : (w:ℝ) * Real.log y / 25 - 4 * Real.log y ≤ Real.log Cc := by
    have h1 := Real.log_le_log hR0 H5
    rw [Real.log_pow, Real.log_mul hCc0.ne' hD.ne', Real.log_mul hlx0.ne' hD0.ne'] at h1
    have h2 : Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) - 1 :=
      Real.log_le_sub_one_of_pos hD0
    have h3 := mul_le_mul_of_nonneg_left hlogB (show (0:ℝ) ≤ w by linarith)
    linarith
  have hl2 := Real.log_two_lt_d9
  norm_num at hl2
  have hlH : 0 ≤ Real.log ((Hmax:ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg Hmax : (0:ℝ) ≤ Hmax)])
  have hnR : (200:ℝ) ≤ n := by exact_mod_cast hn
  have hl2n : 0 ≤ Real.log (2 * (n:ℝ)) := Real.log_nonneg (by linarith)
  have hg : Real.log x / 200 + Real.log (2 * (n:ℝ)) ≤ Real.log Cc := by linarith
  have hh : 2 * Real.log ((Hmax:ℝ) + 1) + 40 * (Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y)
      < Real.log Cc := by linarith
  exact P246fSizesLam.finish ℓ₀ n Hmax l₀ lam L Cc hℓ₀ hn (by linarith) hyl hx0 hlx0 hlam2 hlamy hV
    H3 H4 H2 hCc0 hg hh
