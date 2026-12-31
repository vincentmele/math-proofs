/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_window`, Prove2Me theorem 37afc006-5db6-59c3-b556-6d844f13cf2d
  https://prove2.me/theorems/37afc006-5db6-59c3-b556-6d844f13cf2d
Submission 6d4557d2-3010-4147-b96a-56eb01fb0112 by vincentmele,
  submitted 2026-12-30 04:40 UTC, accepted 2026-12-30 04:44 UTC.
Statement by vincentmele, published 2026-12-30 04:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:44 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_window`;
  14 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! Proof of `LarsenShiftedCarmichael.p246n_window`: the numerical window of the amplified large sieve.
Write `L = log x`, `lam = log L`, `u = s + 1`, `M = n log(2X) = log Q`. Every term is bounded by `exp` of an explicit
exponent; with `u ≤ 2L/lam³` each exponent is at most `-4`, and `16 e^{-4} < 1`. -/

namespace LarsenShiftedCarmichael.P246nWD

private lemma wd_exp4 : 16 * Real.exp (-4) < 1 := by
  have h2 : (5 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at this
    linarith
  have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have h4' : (25 : ℝ) ≤ Real.exp 4 := by rw [h4]; nlinarith
  have hpos := Real.exp_pos (-4)
  have : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

private lemma wd_term {y : ℝ} (hy : y ≤ -4) : 4 * Real.exp y ≤ 4 * Real.exp (-4) := by
  have := Real.exp_le_exp.mpr hy
  linarith

/-- `u = s + 1 ≤ 2 L / lam³`, and consequences. -/
private lemma wd_u (L lam u : ℝ) (hl1 : 1 ≤ lam) (hL : 0 < L) (hu4 : 4 ≤ u) (hu : u < L / lam ^ 3 + 1) :
    u ≤ 2 * L / lam ^ 3 ∧ u * lam ≤ 2 * L / lam ^ 2 ∧ u ≤ 2 * L := by
  have hlam0 : 0 < lam := by linarith
  have hlam3 : 1 ≤ lam ^ 3 := one_le_pow₀ hl1
  have huR : u ≤ 2 * L / lam ^ 3 := by
    have : 2 * L / lam ^ 3 = L / lam ^ 3 + L / lam ^ 3 := by ring
    linarith
  refine ⟨huR, ?_, ?_⟩
  · calc u * lam ≤ (2 * L / lam ^ 3) * lam := mul_le_mul_of_nonneg_right huR hlam0.le
      _ = 2 * L / lam ^ 2 := by field_simp
  · have : 2 * L / lam ^ 3 ≤ 2 * L := div_le_self (by linarith) hlam3
    linarith

/-- Bounds for `n`: `1 ≤ n ≤ u K₁` and `4 n ≤ L`. -/
private lemma wd_n (ι C L lam Λ u K₁ : ℝ) (n : ℕ) (hι : 0 < ι) (hC0 : 0 < C) (hL : 0 < L) (hl1 : 1 ≤ lam)
    (hK : 3 * C / ι + 1 = K₁) (hl2 : 8 * K₁ ≤ lam) (hu4 : 4 ≤ u) (huR : u ≤ 2 * L / lam ^ 3)
    (hΛ1 : ι * L ≤ Λ) (hn1 : 3 * C * u * L ≤ n * Λ) (hn2 : n * Λ ≤ 3 * C * u * L + Λ) :
    (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ u * K₁ ∧ 4 * (n : ℝ) ≤ L := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (mul_pos hι hL) hΛ1
  have hK0 : 0 < K₁ := by rw [← hK]; positivity
  have hlam3pos : 0 < lam ^ 3 := by positivity
  have hn0 : 0 < (n : ℝ) := by
    have h3 : 0 < 3 * C * u * L := by positivity
    have : 0 < (n : ℝ) * Λ := lt_of_lt_of_le h3 hn1
    exact pos_of_mul_pos_left this hΛ0.le
  have hn1' : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast hn0
    exact_mod_cast this
  have hn_le : (n : ℝ) ≤ u * K₁ := by
    have h1 : ((n : ℝ) - 1) * Λ ≤ 3 * C * u * L := by linarith
    have h2 : (n : ℝ) - 1 ≤ 3 * C * u / ι := by
      by_contra h
      push_neg at h
      have e1 : 3 * C * u * L < ((n : ℝ) - 1) * (ι * L) := by
        calc 3 * C * u * L = (3 * C * u / ι) * (ι * L) := by field_simp
          _ < ((n : ℝ) - 1) * (ι * L) := mul_lt_mul_of_pos_right h (by positivity)
      have e2 : ((n : ℝ) - 1) * (ι * L) ≤ ((n : ℝ) - 1) * Λ :=
        mul_le_mul_of_nonneg_left hΛ1 (by linarith)
      linarith
    have h3 : 3 * C * u / ι + 1 ≤ u * K₁ := by
      rw [← hK]
      have : u * (3 * C / ι + 1) = 3 * C * u / ι + u := by field_simp
      rw [this]
      linarith
    linarith
  refine ⟨hn1', hn_le, ?_⟩
  have e1 : 4 * (u * K₁) ≤ 8 * L * K₁ / lam ^ 3 := by
    calc 4 * (u * K₁) = 4 * K₁ * u := by ring
      _ ≤ 4 * K₁ * (2 * L / lam ^ 3) := mul_le_mul_of_nonneg_left huR (by positivity)
      _ = 8 * L * K₁ / lam ^ 3 := by ring
  have e2 : 8 * L * K₁ / lam ^ 3 ≤ L := by
    rw [div_le_iff₀ hlam3pos]
    have hl3 : lam ≤ lam ^ 3 := le_self_pow₀ hl1 (by norm_num)
    have h8 : 8 * K₁ ≤ lam ^ 3 := by linarith
    have := mul_le_mul_of_nonneg_left h8 hL.le
    linarith
  linarith

private lemma wd_Lpow (L lam : ℝ) (hlamL : Real.exp lam = L) (k : ℕ) : L ^ k = Real.exp (k * lam) := by
  rw [← hlamL, ← Real.exp_nat_mul]

/-- The prefactor `(4L⁵)^n n^{nw}`. -/
private lemma wd_P0 (L lam u K₁ : ℝ) (n w : ℕ) (hlamL : Real.exp lam = L) (hL1 : 8 ≤ L) (hl1 : 1 ≤ lam)
    (hn1 : (1 : ℝ) ≤ n) (hnL : (n : ℝ) ≤ L) (hn_le : (n : ℝ) ≤ u * K₁) :
    (4 * L ^ 5) ^ n * (n : ℝ) ^ (n * w) ≤ Real.exp (u * K₁ * (7 + w) * lam) := by
  have hL : 0 < L := by linarith
  have h4 : 4 * L ^ 5 ≤ L ^ 7 := by
    have : (4 : ℝ) ≤ L ^ 2 := by nlinarith
    have h5 : 0 ≤ L ^ 5 := by positivity
    calc 4 * L ^ 5 ≤ L ^ 2 * L ^ 5 := mul_le_mul_of_nonneg_right this h5
      _ = L ^ 7 := by ring
  have h1 : (4 * L ^ 5) ^ n ≤ (L ^ 7) ^ n := pow_le_pow_left₀ (by positivity) h4 n
  have h2 : (n : ℝ) ^ (n * w) ≤ L ^ (n * w) := pow_le_pow_left₀ (by positivity) hnL _
  calc (4 * L ^ 5) ^ n * (n : ℝ) ^ (n * w) ≤ (L ^ 7) ^ n * L ^ (n * w) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = L ^ (7 * n + n * w) := by rw [← pow_mul, ← pow_add]
    _ = Real.exp (((7 * n + n * w : ℕ) : ℝ) * lam) := wd_Lpow L lam hlamL _
    _ ≤ Real.exp (u * K₁ * (7 + w) * lam) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have h7 : (0 : ℝ) ≤ (7 + w) * lam := by positivity
        have := mul_le_mul_of_nonneg_right hn_le h7
        linarith

/-- The diagonal factor `(1 + log Q)^{s-1}`. -/
private lemma wd_diag (C L lam M u : ℝ) (s : ℕ) (hlamL : Real.exp lam = L) (hC0 : 0 < C) (hL1 : 8 ≤ L)
    (hL2 : 4 + 8 * C ≤ L) (hs1 : 1 ≤ s) (hsu : (s : ℝ) + 1 = u) (hM0 : 0 ≤ M)
    (hM2 : M ≤ 6 * C * L ^ 2 + 2 * L) :
    (1 + M) ^ (s - 1) ≤ Real.exp (3 * u * lam) := by
  have hL : 0 < L := by linarith
  have hlam : 0 ≤ lam := by
    rw [← Real.log_exp lam, hlamL]
    exact Real.log_nonneg (by linarith)
  have hL3 : (4 + 8 * C) * L ^ 2 ≤ L ^ 3 := by
    calc (4 + 8 * C) * L ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hL2 (by positivity)
      _ = L ^ 3 := by ring
  have hb : 1 + M ≤ L ^ 3 := by
    have h1 : 1 + 2 * L ≤ 4 * L ^ 2 := by nlinarith
    have h2 : 6 * C * L ^ 2 ≤ 8 * C * L ^ 2 := by
      have : 0 ≤ C * L ^ 2 := by positivity
      linarith
    nlinarith
  calc (1 + M) ^ (s - 1) ≤ (L ^ 3) ^ (s - 1) := pow_le_pow_left₀ (by linarith) hb _
    _ = L ^ (3 * (s - 1)) := by rw [← pow_mul]
    _ = Real.exp (((3 * (s - 1) : ℕ) : ℝ) * lam) := wd_Lpow L lam hlamL _
    _ ≤ Real.exp (3 * u * lam) := by
        apply Real.exp_le_exp.mpr
        have : ((3 * (s - 1) : ℕ) : ℝ) ≤ 3 * u := by
          push_cast [Nat.cast_sub hs1]
          linarith
        exact mul_le_mul_of_nonneg_right this hlam

/-- The exponential factor `exp (A (s+1) log (s + log Q + 2 C L))`. -/
private lemma wd_E (A C L lam M u : ℝ) (s : ℕ) (hlamL : Real.exp lam = L) (hA : 0 < A) (hC0 : 0 < C)
    (hL1 : 8 ≤ L) (hL2 : 4 + 8 * C ≤ L) (hsu : (s : ℝ) + 1 = u) (huL : u ≤ 2 * L) (hM0 : 0 ≤ M)
    (hM2 : M ≤ 6 * C * L ^ 2 + 2 * L) :
    Real.exp (A * u * Real.log (s + M + 2 * C * L)) ≤ Real.exp (3 * A * u * lam) := by
  have hL : 0 < L := by linarith
  have hu0 : 0 ≤ u := by have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith
  apply Real.exp_le_exp.mpr
  have hCL : 0 < C * L := mul_pos hC0 hL
  have hpos : 0 < (s : ℝ) + M + 2 * C * L := by
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  have hL3 : (4 + 8 * C) * L ^ 2 ≤ L ^ 3 := by
    calc (4 + 8 * C) * L ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hL2 (by positivity)
      _ = L ^ 3 := by ring
  have hb : (s : ℝ) + M + 2 * C * L ≤ L ^ 3 := by
    have h1 : 4 * L ≤ 4 * L ^ 2 := by nlinarith
    have h2 : 2 * (C * L) ≤ 2 * (C * L ^ 2) := by
      have : L ≤ L ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this hC0.le
      linarith
    have h3 : 8 * C * L ^ 2 = 6 * C * L ^ 2 + 2 * (C * L ^ 2) := by ring
    have h4 : 2 * C * L = 2 * (C * L) := by ring
    have h5 : (4 + 8 * C) * L ^ 2 = 4 * L ^ 2 + 8 * C * L ^ 2 := by ring
    linarith
  have hlog : Real.log ((s : ℝ) + M + 2 * C * L) ≤ 3 * lam := by
    calc Real.log ((s : ℝ) + M + 2 * C * L) ≤ Real.log (L ^ 3) := Real.log_le_log hpos hb
      _ = 3 * lam := by rw [Real.log_pow, ← hlamL, Real.log_exp]; push_cast; ring
  have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ A * u by positivity)
  linarith

/-- The binding term: `u lam W + 4 ≤ c₀ √M`. -/
private lemma wd_sqrt (C c₀ W L lam M u : ℝ) (hC0 : 0 < C) (hc₀ : 0 < c₀) (hL : 0 < L) (hl1 : 1 ≤ lam)
    (hW3 : 3 ≤ W) (hu4 : 4 ≤ u) (huR : u ≤ 2 * L / lam ^ 3) (hn1 : 3 * C * u * L ≤ M)
    (hl5 : 8 * W ^ 2 / (3 * c₀ ^ 2 * C) ≤ lam) :
    u * lam * W + 4 ≤ c₀ * Real.sqrt M := by
  have hlam0 : 0 < lam := by linarith
  have hM0 : 0 ≤ M := le_trans (by positivity) hn1
  have hsq : (u * lam * W + 4) ^ 2 ≤ c₀ ^ 2 * M := by
    have h12 : 4 ≤ u * lam * W := by
      have h1 : 4 ≤ u * lam := by nlinarith
      have h2 : 0 ≤ u * lam := by positivity
      nlinarith
    have e1 : (u * lam * W + 4) ^ 2 ≤ (2 * (u * lam * W)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have e3 : u * lam ^ 2 * W ^ 2 ≤ 2 * L * W ^ 2 / lam := by
      calc u * lam ^ 2 * W ^ 2 = u * (lam ^ 2 * W ^ 2) := by ring
        _ ≤ (2 * L / lam ^ 3) * (lam ^ 2 * W ^ 2) := mul_le_mul_of_nonneg_right huR (by positivity)
        _ = 2 * L * W ^ 2 / lam := by field_simp
    have e4 : 8 * W ^ 2 ≤ 3 * c₀ ^ 2 * C * lam := by
      rw [div_le_iff₀ (by positivity)] at hl5
      linarith
    have e5 : 2 * L * W ^ 2 / lam ≤ 3 * c₀ ^ 2 * C * L / 4 := by
      rw [div_le_iff₀ hlam0]
      have := mul_le_mul_of_nonneg_left e4 hL.le
      linarith
    have e6 : 3 * c₀ ^ 2 * C * u * L ≤ c₀ ^ 2 * M := by
      have := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ c₀ ^ 2 by positivity)
      linarith
    have e7 : 4 * u * (u * lam ^ 2 * W ^ 2) ≤ 4 * u * (3 * c₀ ^ 2 * C * L / 4) :=
      mul_le_mul_of_nonneg_left (e3.trans e5) (by positivity)
    have e8 : (2 * (u * lam * W)) ^ 2 = 4 * u * (u * lam ^ 2 * W ^ 2) := by ring
    have e9 : 4 * u * (3 * c₀ ^ 2 * C * L / 4) = 3 * c₀ ^ 2 * C * u * L := by ring
    linarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hc₀.le] at h

/-- Assembly: the product is below `16 e^{-4} < 1` once the four exponents are at most `-4`. -/
private lemma wd_assemble (P₀ D E a p q r e t m1 m2 : ℝ) (hP₀ : 0 ≤ P₀) (hP : P₀ ≤ Real.exp a)
    (hD0 : 0 ≤ D) (hD : D ≤ Real.exp p) (hE0 : 0 ≤ E) (hE : E ≤ Real.exp r)
    (h1 : a + p - q ≤ -4) (h2 : a + r + e ≤ -4) (h3 : a + r + t + m1 ≤ -4) (h4 : a + r + m2 ≤ -4) :
    P₀ * (4 * D / Real.exp q + 4 * E * (Real.exp e + Real.exp t * Real.exp m1 + Real.exp m2)) < 1 := by
  have hZ0 : 0 ≤ Real.exp e + Real.exp t * Real.exp m1 + Real.exp m2 := by positivity
  have hbr0 : 0 ≤ 4 * D / Real.exp q + 4 * E * (Real.exp e + Real.exp t * Real.exp m1 + Real.exp m2) := by
    positivity
  have hbr : 4 * D / Real.exp q + 4 * E * (Real.exp e + Real.exp t * Real.exp m1 + Real.exp m2) ≤
      4 * Real.exp p / Real.exp q + 4 * Real.exp r * (Real.exp e + Real.exp t * Real.exp m1 + Real.exp m2) :=
    add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num)) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) hZ0)
  have hid : Real.exp a * (4 * Real.exp p / Real.exp q +
      4 * Real.exp r * (Real.exp e + Real.exp t * Real.exp m1 + Real.exp m2)) =
      4 * Real.exp (a + p - q) + 4 * Real.exp (a + r + e) + 4 * Real.exp (a + r + t + m1) +
        4 * Real.exp (a + r + m2) := by
    simp only [Real.exp_add, Real.exp_sub]
    ring
  calc P₀ * (4 * D / Real.exp q + 4 * E * (Real.exp e + Real.exp t * Real.exp m1 + Real.exp m2))
      ≤ Real.exp a * (4 * Real.exp p / Real.exp q +
          4 * Real.exp r * (Real.exp e + Real.exp t * Real.exp m1 + Real.exp m2)) :=
        mul_le_mul hP hbr hbr0 (Real.exp_pos _).le
    _ = _ := hid
    _ ≤ 4 * Real.exp (-4) + 4 * Real.exp (-4) + 4 * Real.exp (-4) + 4 * Real.exp (-4) :=
        add_le_add (add_le_add (add_le_add (wd_term h1) (wd_term h2)) (wd_term h3)) (wd_term h4)
    _ = 16 * Real.exp (-4) := by ring
    _ < 1 := wd_exp4


/-- Comparison of the exponents with `u lam W`. -/
private lemma wd_W (u lam K w A W a : ℝ) (ha : a = u * K * (7 + w) * lam) (hKW : K * (7 + w) + 3 * A + 3 ≤ W)
    (hul : 0 ≤ u * lam) (hA : 0 ≤ A) :
    a + 3 * u * lam ≤ u * lam * W ∧ a + 3 * A * u * lam ≤ u * lam * W := by
  constructor
  · have h := mul_le_mul_of_nonneg_left (show K * (7 + w) + 3 ≤ W by linarith) hul
    have e : a + 3 * u * lam = u * lam * (K * (7 + w) + 3) := by rw [ha]; ring
    linarith
  · have h := mul_le_mul_of_nonneg_left (show K * (7 + w) + 3 * A ≤ W by linarith) hul
    have e : a + 3 * A * u * lam = u * lam * (K * (7 + w) + 3 * A) := by rw [ha]; ring
    linarith

/-- The four exponents are at most `-4`. -/
private lemma wd_expo (c C A c₀ W L lam u M a : ℝ) (hc : 0 < c) (hC : 1 < C) (hL : 0 < L) (hl1 : 1 ≤ lam)
    (hu4 : 4 ≤ u) (hulam : u * lam ≤ 2 * L / lam ^ 2) (hW0 : 0 ≤ W) (hW1 : a + 3 * u * lam ≤ u * lam * W)
    (hW2 : a + 3 * A * u * lam ≤ u * lam * W) (hl3 : 4 * W / c ≤ lam) (hl4 : 4 * W / C ≤ lam)
    (hL3 : 8 / c ≤ L) (hL1 : 8 ≤ L) (hn1 : 3 * C * u * L ≤ M) (hsq : u * lam * W + 4 ≤ c₀ * Real.sqrt M) :
    a + 3 * u * lam - L * c ≤ -4 ∧ a + 3 * A * u * lam + -c₀ * Real.sqrt M ≤ -4 ∧
      a + 3 * A * u * lam + L * (2 * C) + M * (-1 / u) ≤ -4 ∧ a + 3 * A * u * lam + M * (-1 / (2 * u)) ≤ -4 := by
  have hC0 : 0 < C := by linarith
  have hlam0 : 0 < lam := by linarith
  have huW : u * lam * W ≤ 2 * L * W / lam ^ 2 := by
    calc u * lam * W ≤ 2 * L / lam ^ 2 * W := mul_le_mul_of_nonneg_right hulam hW0
      _ = 2 * L * W / lam ^ 2 := by ring
  have hlam2 : lam ≤ lam ^ 2 := le_self_pow₀ hl1 (by norm_num)
  have hlam2pos : 0 < lam ^ 2 := by positivity
  have hWc : 2 * L * W / lam ^ 2 ≤ c * L / 2 := by
    rw [div_le_iff₀ hlam2pos]
    have h1 : 4 * W ≤ c * lam := by rw [div_le_iff₀ hc] at hl3; linarith
    have h2 : c * lam ≤ c * lam ^ 2 := mul_le_mul_of_nonneg_left hlam2 hc.le
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hL.le
    have e1 : 2 * L * W = L * (4 * W) / 2 := by ring
    have e2 : c * L / 2 * lam ^ 2 = L * (c * lam ^ 2) / 2 := by ring
    rw [e1, e2]
    linarith
  have hWC : 2 * L * W / lam ^ 2 ≤ C * L / 2 := by
    rw [div_le_iff₀ hlam2pos]
    have h1 : 4 * W ≤ C * lam := by rw [div_le_iff₀ hC0] at hl4; linarith
    have h2 : C * lam ≤ C * lam ^ 2 := mul_le_mul_of_nonneg_left hlam2 hC0.le
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hL.le
    have e1 : 2 * L * W = L * (4 * W) / 2 := by ring
    have e2 : C * L / 2 * lam ^ 2 = L * (C * lam ^ 2) / 2 := by ring
    rw [e1, e2]
    linarith
  have hcL : 8 ≤ c * L := by rw [div_le_iff₀ hc] at hL3; linarith
  have hCL : 8 ≤ C * L := by
    have := mul_le_mul_of_nonneg_right hC.le hL.le
    linarith
  have hMu : 3 * C * L ≤ M / u := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hLc : L * c = c * L := by ring
  have hL2C : L * (2 * C) = 2 * (C * L) := by ring
  have hm1 : M * (-1 / u) = -(M / u) := by ring
  have hm2 : M * (-1 / (2 * u)) = -(M / u) / 2 := by ring
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [hm1]; linarith
  · rw [hm2]; linarith

/-- The window for one `(s, X, n)`, in the variables of the statement. -/
private lemma wd_core (ι c C A c₀ W x X : ℝ) (s n : ℕ) (hι : 0 < ι) (hc : 0 < c) (hC : 1 < C) (hA : 0 < A)
    (hc₀ : 0 < c₀) (hW : W = (3 * C / ι + 1) * (7 + (⌊1 / ι⌋₊ : ℝ)) + 3 * A + 3) (hx : 0 < x)
    (hL1 : 8 ≤ Real.log x) (hL2 : 4 + 8 * C ≤ Real.log x) (hL3 : 8 / c ≤ Real.log x)
    (hl1 : 1 ≤ Real.log (Real.log x)) (hl2 : 8 * (3 * C / ι + 1) ≤ Real.log (Real.log x))
    (hl3 : 4 * W / c ≤ Real.log (Real.log x)) (hl4 : 4 * W / C ≤ Real.log (Real.log x))
    (hl5 : 8 * W ^ 2 / (3 * c₀ ^ 2 * C) ≤ Real.log (Real.log x))
    (hs3 : 3 ≤ s) (hsR : (s : ℝ) < Real.log x / Real.log (Real.log x) ^ 3)
    (hX1 : x ^ ι ≤ 2 * X) (hX2 : X ≤ x)
    (hn1 : 3 * C * (s + 1) * Real.log x ≤ n * Real.log (2 * X))
    (hn2 : n * Real.log (2 * X) ≤ 3 * C * (s + 1) * Real.log x + Real.log (2 * X)) :
    4 * (n : ℝ) ≤ Real.log x ∧ 16 ≤ (2 * X) ^ n ∧
        (4 * Real.log x ^ 5) ^ n * (n : ℝ) ^ (n * ⌊1 / ι⌋₊) *
          (4 * (1 + Real.log ((2 * X) ^ n)) ^ (s - 1) / x ^ c +
            4 * Real.exp (A * (s + 1) * Real.log (s + Real.log ((2 * X) ^ n) + 2 * C * Real.log x)) *
              (Real.exp (-c₀ * Real.sqrt (Real.log ((2 * X) ^ n))) +
                x ^ (2 * C) * ((2 * X) ^ n) ^ (-1 / ((s : ℝ) + 1)) +
                ((2 * X) ^ n) ^ (-1 / (2 * ((s : ℝ) + 1))))) < 1 := by
  have hxι : 0 < x ^ ι := Real.rpow_pos_of_pos hx ι
  have h2X : 0 < 2 * X := lt_of_lt_of_le hxι hX1
  have hQpos : 0 < (2 * X) ^ n := pow_pos h2X n
  have hlogQ : Real.log ((2 * X) ^ n) = n * Real.log (2 * X) := by rw [Real.log_pow]
  have hΛ1 : ι * Real.log x ≤ Real.log (2 * X) := by
    have := Real.log_le_log hxι hX1
    rwa [Real.log_rpow hx] at this
  have hΛ2 : Real.log (2 * X) ≤ 2 * Real.log x := by
    have h := Real.log_le_log h2X (by linarith : 2 * X ≤ 2 * x)
    rw [Real.log_mul (by norm_num) hx.ne'] at h
    have := Real.log_two_lt_d9
    linarith
  have hLpos : 0 < Real.log x := by linarith
  have hlamL : Real.exp (Real.log (Real.log x)) = Real.log x := Real.exp_log hLpos
  have hC0 : 0 < C := by linarith
  have hs3' : (3 : ℝ) ≤ s := by exact_mod_cast hs3
  have hW3 : 3 ≤ W := by
    have : 0 ≤ (3 * C / ι + 1) * (7 + (⌊1 / ι⌋₊ : ℝ)) := by positivity
    rw [hW]
    linarith
  rw [Real.rpow_def_of_pos hx c, Real.rpow_def_of_pos hx (2 * C), Real.rpow_def_of_pos hQpos,
    Real.rpow_def_of_pos hQpos, hlogQ]
  set L := Real.log x with hL
  set lam := Real.log L with hlam
  set Λ := Real.log (2 * X) with hΛ
  set w := ⌊1 / ι⌋₊ with hw
  set u : ℝ := (s : ℝ) + 1 with hu
  have hu4 : 4 ≤ u := by rw [hu]; linarith
  obtain ⟨huR, hulam, huL⟩ := wd_u L lam u hl1 hLpos hu4 (by rw [hu]; linarith)
  obtain ⟨hn1', hn_le, hn4⟩ := wd_n ι C L lam Λ u (3 * C / ι + 1) n hι hC0 hLpos hl1 rfl hl2 hu4 huR
    hΛ1 hn1 hn2
  have h16 : 16 ≤ (2 * X) ^ n := by
    rw [← Real.exp_log hQpos, hlogQ]
    have h1 := Real.add_one_le_exp ((n : ℝ) * Λ)
    have h2 : 12 ≤ 3 * C * u := by nlinarith
    have h3 : 96 ≤ 3 * C * u * L := by nlinarith
    linarith
  refine ⟨hn4, h16, ?_⟩
  set M := (n : ℝ) * Λ with hM
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (mul_pos hι hLpos) hΛ1
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hM2 : M ≤ 6 * C * L ^ 2 + 2 * L := by
    have : 3 * C * u * L ≤ 6 * C * L ^ 2 := by
      calc 3 * C * u * L = (3 * C * L) * u := by ring
        _ ≤ (3 * C * L) * (2 * L) := mul_le_mul_of_nonneg_left huL (by positivity)
        _ = 6 * C * L ^ 2 := by ring
    linarith
  have hP := wd_P0 L lam u (3 * C / ι + 1) n w hlamL hL1 hl1 hn1' (by linarith) hn_le
  have hD := wd_diag C L lam M u s hlamL hC0 hL1 hL2 (by omega) hu.symm hM0 hM2
  have hE := wd_E A C L lam M u s hlamL hA hC0 hL1 hL2 hu.symm huL hM0 hM2
  have hsq := wd_sqrt C c₀ W L lam M u hC0 hc₀ hLpos hl1 hW3 hu4 huR hn1 hl5
  have hlam0 : 0 < lam := by linarith
  obtain ⟨hW1, hW2⟩ := wd_W u lam (3 * C / ι + 1) w A W (u * (3 * C / ι + 1) * (7 + w) * lam) rfl
    (by rw [hW]) (by positivity) hA.le
  obtain ⟨hy1, hy2, hy3, hy4⟩ := wd_expo c C A c₀ W L lam u M _ hc hC hLpos hl1 hu4 hulam (by linarith)
    hW1 hW2 hl3 hl4 hL3 hL1 hn1 hsq
  exact wd_assemble _ _ _ _ (3 * u * lam) (L * c) (3 * A * u * lam) (-c₀ * Real.sqrt M) (L * (2 * C))
    (M * (-1 / u)) (M * (-1 / (2 * u))) (by positivity) hP (by positivity) hD (Real.exp_pos _).le hE
    hy1 hy2 hy3 hy4

end LarsenShiftedCarmichael.P246nWD

namespace LarsenShiftedCarmichael.P246nWD

/-- `L/lam³ < x^ι` and `4 w L^{w+6} ≤ x^ι` for `L = log x` large. -/
private lemma wd_xonly (ι x : ℝ) (hι : 0 < ι) (hx : 0 < x) (hl1 : 1 ≤ Real.log (Real.log x))
    (hL8 : 8 ≤ Real.log x) (hLι : 3 / ι ^ 2 ≤ Real.log x)
    (hLw : 4 * (⌊1 / ι⌋₊ : ℝ) * ((⌊1 / ι⌋₊ + 7).factorial : ℝ) / ι ^ (⌊1 / ι⌋₊ + 7) ≤ Real.log x) :
    Real.log x / Real.log (Real.log x) ^ 3 < x ^ ι ∧
      4 * (⌊1 / ι⌋₊ : ℝ) * Real.log x ^ (⌊1 / ι⌋₊ + 6) ≤ x ^ ι := by
  rw [Real.rpow_def_of_pos hx]
  set L := Real.log x with hL
  set w := ⌊1 / ι⌋₊ with hw
  have hL0 : 0 < L := by linarith
  have hιL : 0 ≤ L * ι := by positivity
  constructor
  · have h1 : L / Real.log L ^ 3 ≤ L := div_le_self hL0.le (one_le_pow₀ hl1)
    have hq := Real.quadratic_le_exp_of_nonneg hιL
    have hι2 : 3 ≤ L * ι ^ 2 := by rw [div_le_iff₀ (by positivity)] at hLι; linarith
    have h2 : (L * ι) ^ 2 / 2 = L * (L * ι ^ 2) / 2 := by ring
    have h3 : 3 * L ≤ L * (L * ι ^ 2) := by
      have := mul_le_mul_of_nonneg_left hι2 hL0.le
      linarith
    linarith
  · have hF : (0 : ℝ) < ((w + 7).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hιp : 0 < ι ^ (w + 7) := pow_pos hι _
    have h1 : 4 * (w : ℝ) * ((w + 7).factorial : ℝ) ≤ L * ι ^ (w + 7) := by
      rw [div_le_iff₀ hιp] at hLw
      linarith
    have h2 : (L * ι) ^ (w + 7) = (L * ι ^ (w + 7)) * L ^ (w + 6) := by ring
    have h3 : 4 * (w : ℝ) * L ^ (w + 6) ≤ (L * ι) ^ (w + 7) / ((w + 7).factorial : ℝ) := by
      rw [le_div_iff₀ hF, h2]
      have := mul_le_mul_of_nonneg_right h1 (pow_pos hL0 (w + 6)).le
      calc 4 * (w : ℝ) * L ^ (w + 6) * ((w + 7).factorial : ℝ)
          = 4 * (w : ℝ) * ((w + 7).factorial : ℝ) * L ^ (w + 6) := by ring
        _ ≤ _ := this
    exact h3.trans (Real.pow_div_factorial_le_exp _ hιL _)

end LarsenShiftedCarmichael.P246nWD

open LarsenShiftedCarmichael.P246nWD in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_window (ι c C A c₀ ε : ℝ) (hι : 0 < ι) (hc : 0 < c) (hC : 1 < C) (hA : 0 < A)
    (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      1 < x ∧ 4 / ε ≤ Real.log x ∧ 2 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧
      Real.log x / Real.log (Real.log x) ^ 3 < x ^ ι ∧
      4 * (⌊1 / ι⌋₊ : ℝ) * Real.log x ^ (⌊1 / ι⌋₊ + 6) ≤ x ^ ι ∧
      ∀ s : ℕ, 3 ≤ s → (s : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 →
      ∀ X : ℝ, x ^ ι ≤ 2 * X → X ≤ x → ∀ n : ℕ,
        3 * C * (s + 1) * Real.log x ≤ n * Real.log (2 * X) →
        n * Real.log (2 * X) ≤ 3 * C * (s + 1) * Real.log x + Real.log (2 * X) →
        4 * (n : ℝ) ≤ Real.log x ∧ 16 ≤ (2 * X) ^ n ∧
        (4 * Real.log x ^ 5) ^ n * (n : ℝ) ^ (n * ⌊1 / ι⌋₊) *
          (4 * (1 + Real.log ((2 * X) ^ n)) ^ (s - 1) / x ^ c +
            4 * Real.exp (A * (s + 1) * Real.log (s + Real.log ((2 * X) ^ n) + 2 * C * Real.log x)) *
              (Real.exp (-c₀ * Real.sqrt (Real.log ((2 * X) ^ n))) +
                x ^ (2 * C) * ((2 * X) ^ n) ^ (-1 / ((s : ℝ) + 1)) +
                ((2 * X) ^ n) ^ (-1 / (2 * ((s : ℝ) + 1))))) < 1 := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (3 * C / ι + 1) * (7 + (⌊1 / ι⌋₊ : ℝ)) + 3 * A + 3 := ⟨_, rfl⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l : ℝ, l = max (max 1 (8 * (3 * C / ι + 1)))
      (max (max (4 * W / c) (4 * W / C)) (8 * W ^ 2 / (3 * c₀ ^ 2 * C))) := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀⟩ : ∃ L : ℝ, L = max (max (max 8 (4 + 8 * C)) (max (8 / c) (4 / ε)))
      (max (3 / ι ^ 2) (4 * (⌊1 / ι⌋₊ : ℝ) * ((⌊1 / ι⌋₊ + 7).factorial : ℝ) / ι ^ (⌊1 / ι⌋₊ + 7))) :=
    ⟨_, rfl⟩
  refine ⟨Real.exp (max L₀ (Real.exp l₀)), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLge : max L₀ (Real.exp l₀) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hL0 : L₀ ≤ Real.log x := le_trans (le_max_left _ _) hLge
  have hLl : Real.exp l₀ ≤ Real.log x := le_trans (le_max_right _ _) hLge
  rw [hL₀] at hL0
  simp only [max_le_iff] at hL0
  obtain ⟨⟨⟨hL8, hL2⟩, hL3, hLε⟩, hLι, hLw⟩ := hL0
  have hLpos : 0 < Real.log x := by linarith
  have hl0 : l₀ ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hLpos).mpr hLl
  rw [hl₀] at hl0
  simp only [max_le_iff] at hl0
  obtain ⟨⟨hl1, hl2⟩, ⟨hl3, hl4⟩, hl5⟩ := hl0
  obtain ⟨hR, hw6⟩ := wd_xonly ι x hι hx0 hl1 hL8 hLι hLw
  refine ⟨(Real.log_pos_iff hx0.le).mp hLpos, hLε, by linarith, hl1, hR, hw6, ?_⟩
  intro s hs3 hsR X hX1 hX2 n hn1 hn2
  exact wd_core ι c C A c₀ W x X s n hι hc hC hA hc₀ hW hx0 hL8 hL2 hL3 hl1 hl2 hl3 hl4 hl5 hs3 hsR
    hX1 hX2 hn1 hn2
