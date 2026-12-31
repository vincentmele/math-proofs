/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_gsmallmu`, Prove2Me theorem 48cf4693-fe0a-5bed-a6c4-884252d5b91b
  https://prove2.me/theorems/48cf4693-fe0a-5bed-a6c4-884252d5b91b
Submission 05a3b953-33be-47ae-b4ec-7cf30210dfb4 by vincentmele,
  submitted 2026-12-30 10:51 UTC, accepted 2026-12-30 10:58 UTC.
Statement by vincentmele, published 2026-12-30 09:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 10:58 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_gsmallmu`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246t_refl
import Theorems.Thm_LarsenShiftedCarmichael_p246t_kmod

/-!
# The gamma kernel on `Re s = μ = -1/2 - 1/(2n)` is bounded for `|t| ≤ 4(n+1)²`

By `p246t_refl` (with `m = 2`), `|f|² |P|² D = |e^{nLs}|² |s(s+1)|^{2n}` with `D` as in `p246t_kmod`.
* `1/2 ≤ |t|`: `p246t_kmod` (a) gives `|f|² |t| ≤ 3 · 18^n e^{3/t²}`, hence `|f|² ≤ 6 · 18^n e^{12}`.
* `|t| ≤ 1/2`: `p246t_kmod` (b), `|s(s+1)|² ≤ 1` and `∏_{2≤j≤n} |s+j|² ≥ 1` give `|f|² ≤ 1600^n`.
Both are at most `((n+1)^{6(n+1)})² ≥ 3^{12(n+1)}`.
-/

open Complex NumberField.InfinitePlace

namespace P246iGsmallmu

private lemma mu_bounds (n : ℕ) (hn2 : 2 ≤ n) :
    -3 / 4 ≤ (-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) ∧ (-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) < -1 / 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h1 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have h2 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  constructor <;> linarith

private lemma mu_trig (μ : ℝ) (h1 : -3 / 4 ≤ μ) (h2 : μ < -1 / 2) :
    1 / 16 ≤ Real.cos (Real.pi * μ / 2) ^ 2 ∧ 1 / 4 ≤ Real.sin (Real.pi * μ) ^ 2 := by
  have hpi := Real.pi_pos
  constructor
  · have e : Real.cos (Real.pi * μ / 2) = Real.sin (Real.pi * (1 + μ) / 2) := by
      rw [← Real.sin_add_pi_div_two]; ring_nf
    have hj := Real.mul_le_sin (x := Real.pi * (1 + μ) / 2) (by nlinarith) (by nlinarith)
    have : 2 / Real.pi * (Real.pi * (1 + μ) / 2) = 1 + μ := by field_simp
    rw [this] at hj
    rw [e]; nlinarith
  · have e : Real.sin (Real.pi * μ) = -Real.sin (Real.pi * (1 + μ)) := by
      rw [← Real.sin_sub_pi]; ring_nf
    have hj := Real.mul_le_sin (x := Real.pi * (1 + μ)) (by nlinarith) (by nlinarith)
    have : 2 / Real.pi * (Real.pi * (1 + μ)) = 2 * (1 + μ) := by field_simp
    rw [this] at hj
    rw [e, neg_sq]; nlinarith

private lemma mu_not_int (μ : ℝ) (h1 : -3 / 4 ≤ μ) (h2 : μ < -1 / 2) : ∀ j : ℤ, μ ≠ (j : ℝ) := by
  intro j h
  have a : (-1 : ℝ) < j := by rw [← h]; linarith
  have b : (j : ℝ) < 0 := by rw [← h]; linarith
  have a' : (-1 : ℤ) < j := by exact_mod_cast a
  have b' : j < 0 := by exact_mod_cast b
  omega

/-- The real-number bookkeeping behind `norm_sq_le`. -/
private lemma real_chain (n k r1 : ℕ) (hk : n = k + 1) (hr1 : r1 ≤ n) (t X D p2 q e2 A Y : ℝ)
    (hX : 0 ≤ X) (hD : 0 < D) (hq : 0 < q) (he0 : 0 ≤ e2) (he1 : e2 ≤ 1) (hA0 : 0 < A)
    (hA : A = 1 / 4 + t ^ 2) (hY : Y = 8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2))
    (hid : X * D * p2 = e2 * q ^ k) (hp2 : A ^ k ≤ p2) (hqA : q ≤ 9 / 4 * A ^ 2)
    (hK : Real.pi ^ n * A * A ^ k ≤ Y * D) :
    X * |t| ≤ 3 * 18 ^ n * Real.exp (3 / t ^ 2) := by
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hAk : 0 < A ^ k := by positivity
  have hqk : q ^ k ≤ (9 / 4) ^ k * A ^ k * A ^ k := by
    calc q ^ k ≤ (9 / 4 * A ^ 2) ^ k := pow_le_pow_left₀ hq.le hqA k
      _ = (9 / 4) ^ k * A ^ k * A ^ k := by rw [mul_pow, ← pow_mul, pow_mul']; ring
  have step3 : X * D ≤ (9 / 4) ^ k * A ^ k := by
    have h1 : X * D * A ^ k ≤ X * D * p2 := mul_le_mul_of_nonneg_left hp2 (by positivity)
    have h2 : e2 * q ^ k ≤ 1 * ((9 / 4) ^ k * A ^ k * A ^ k) :=
      mul_le_mul he1 hqk (by positivity) (by norm_num)
    have h3 : X * D * A ^ k ≤ (9 / 4) ^ k * A ^ k * A ^ k := by linarith
    exact le_of_mul_le_mul_right h3 hAk
  have step5 : X * (Real.pi ^ n * A) ≤ Y * (9 / 4) ^ k := by
    have h1 : X * (Real.pi ^ n * A * A ^ k) ≤ X * (Y * D) := mul_le_mul_of_nonneg_left hK hX
    have h2 : X * (Y * D) ≤ Y * ((9 / 4) ^ k * A ^ k) := by
      rw [show X * (Y * D) = Y * (X * D) by ring]
      exact mul_le_mul_of_nonneg_left step3 hY0
    have h3 : X * (Real.pi ^ n * A) * A ^ k ≤ Y * (9 / 4) ^ k * A ^ k := by
      calc X * (Real.pi ^ n * A) * A ^ k = X * (Real.pi ^ n * A * A ^ k) := by ring
        _ ≤ Y * ((9 / 4) ^ k * A ^ k) := h1.trans h2
        _ = Y * (9 / 4) ^ k * A ^ k := by ring
    exact le_of_mul_le_mul_right h3 hAk
  set rA := Real.sqrt A with hrA
  have hrA0 : 0 < rA := Real.sqrt_pos.mpr hA0
  have hrAA : rA * rA = A := Real.mul_self_sqrt hA0.le
  have hsq9 : Real.sqrt (9 / 4 + t ^ 2) ≤ 3 * rA := by
    rw [show (3 : ℝ) * rA = Real.sqrt (9 * A) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    apply Real.sqrt_le_sqrt; rw [hA]; nlinarith [sq_nonneg t]
  have htA : |t| ≤ rA := by
    rw [hrA, ← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; rw [hA]; linarith
  have hpin : 1 ≤ Real.pi ^ n := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have h8 : (8 : ℝ) ^ r1 * (9 / 4) ^ k ≤ 18 ^ n := by
    have a1 : (8 : ℝ) ^ r1 ≤ 8 ^ n := pow_le_pow_right₀ (by norm_num) hr1
    have a2 : (9 / 4 : ℝ) ^ k ≤ (9 / 4) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (8 : ℝ) ^ r1 * (9 / 4) ^ k ≤ 8 ^ n * (9 / 4) ^ n :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = 18 ^ n := by rw [← mul_pow]; norm_num
  have hex := Real.exp_pos (3 / t ^ 2)
  have hfin : X * Real.pi ^ n * rA ≤ 3 * 18 ^ n * Real.exp (3 / t ^ 2) := by
    have h1 : X * (Real.pi ^ n * rA) * rA ≤
        (3 * (8 ^ r1 * (9 / 4) ^ k) * Real.exp (3 / t ^ 2)) * rA := by
      calc X * (Real.pi ^ n * rA) * rA = X * (Real.pi ^ n * A) := by rw [← hrAA]; ring
        _ ≤ Y * (9 / 4) ^ k := step5
        _ = 8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2) * (9 / 4) ^ k := by rw [hY]
        _ ≤ 8 ^ r1 * (3 * rA) * Real.exp (3 / t ^ 2) * (9 / 4) ^ k := by gcongr
        _ = (3 * (8 ^ r1 * (9 / 4) ^ k) * Real.exp (3 / t ^ 2)) * rA := by ring
    have h2 := le_of_mul_le_mul_right h1 hrA0
    calc X * Real.pi ^ n * rA = X * (Real.pi ^ n * rA) := by ring
      _ ≤ 3 * (8 ^ r1 * (9 / 4) ^ k) * Real.exp (3 / t ^ 2) := h2
      _ ≤ 3 * 18 ^ n * Real.exp (3 / t ^ 2) := by gcongr
  calc X * |t| ≤ X * Real.pi ^ n * rA := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hX
        calc |t| = 1 * |t| := by ring
          _ ≤ Real.pi ^ n * rA := mul_le_mul hpin htA (abs_nonneg t) (by positivity)
    _ ≤ _ := hfin

/-- The modulus of the kernel on the line, for `|t| ≥ 1/2`. -/
private theorem norm_sq_le (n r1 r2 : ℕ) (hn : r1 + 2 * r2 = n) (hn2 : 2 ≤ n) (t : ℝ) (ht : 1 / 2 ≤ |t|) :
    ‖(Complex.Gammaℝ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ r1 *
          Complex.Gammaℂ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ r2) /
        ((Complex.Gammaℝ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ r1 *
            Complex.Gammaℂ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ r2) *
          ∏ j ∈ Finset.range (n + 1), ((((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ)))‖ ^ 2
        * |t| ≤ 3 * 18 ^ n * Real.exp (3 / t ^ 2) := by
  set μ : ℝ := -1 / 2 - 1 / (2 * (n : ℝ)) with hμ
  obtain ⟨hμ1, hμ2⟩ := mu_bounds n hn2
  rw [← hμ] at hμ1 hμ2
  obtain ⟨hcos, hsin⟩ := mu_trig μ hμ1 hμ2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set s : ℂ := (μ : ℂ) + (t : ℂ) * I with hs
  have hsint : ∀ k : ℤ, s ≠ (k : ℂ) := by
    intro k h; have := congrArg Complex.re h; simp [hs] at this; exact mu_not_int μ hμ1 hμ2 k this
  have hsj : ∀ j : ℕ, s + (j : ℂ) ≠ 0 := by
    intro j h; exact hsint (-(j : ℤ)) (by push_cast; linear_combination h)
  have hx : 2 * (n : ℝ) * (3 / 2 - (μ + ((2 : ℕ) : ℝ))) = 1 := by
    rw [hμ]; push_cast; field_simp; ring
  have hK := (LarsenShiftedCarmichael.p246t_kmod n r1 r2 2 hn hn2 μ hx hcos hsin t).1 ht
  rw [← hs] at hK
  have hR := LarsenShiftedCarmichael.p246t_refl n r1 r2 2 hn s hsint
  rw [div_mul_eq_div_div, hR]
  -- names
  set E := Complex.exp ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s) with hE
  set Q := ∏ j ∈ Finset.range 2, (s + (j : ℂ)) with hQ
  set P := ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) with hP
  set Γw := Complex.Gamma (s + ((2 : ℕ) : ℂ)) with hΓw
  set C := 2 * Complex.cos ((Real.pi : ℂ) * s / 2) with hC
  set S := 2 * Complex.sin ((Real.pi : ℂ) * s) with hS
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hsj j)
  set A : ℝ := 1 / 4 + t ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have ht0 : 0 < |t| := by linarith
  -- |E| ≤ 1
  have hE1 : ‖E‖ ≤ 1 := by
    rw [hE, Complex.norm_exp]
    have : ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s).re = n * Real.log (2 * Real.pi) * μ := by
      simp [hs]
    rw [this, Real.exp_le_one_iff]
    have hL : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    have : (n : ℝ) * Real.log (2 * Real.pi) * μ = -((n : ℝ) * Real.log (2 * Real.pi) * (-μ)) := by ring
    rw [this]; apply neg_nonpos.mpr; apply mul_nonneg (by positivity); linarith
  -- norms of s + j
  have hnsj : ∀ j : ℕ, ‖s + (j : ℂ)‖ ^ 2 = (μ + j) ^ 2 + t ^ 2 := by
    intro j
    have : s + (j : ℂ) = ((μ + j : ℝ) : ℂ) + (t : ℂ) * I := by rw [hs]; push_cast; ring
    rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  -- Q and P
  have hQe : Q = s * (s + 1) := by
    rw [hQ]; simp [Finset.prod_range_succ]
  have hPe : P = s * (s + 1) * ∏ j ∈ Finset.range (n - 1), (s + ((j + 2 : ℕ) : ℂ)) := by
    rw [hP]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show k + 1 + 1 = k + 2 by omega, Finset.prod_range_succ', Finset.prod_range_succ',
      show k + 1 - 1 = k by omega]
    simp only [Nat.cast_zero, add_zero, Nat.cast_one]
    have : ∀ i : ℕ, s + ((i + 1 + 1 : ℕ) : ℂ) = s + ((i + 2 : ℕ) : ℂ) := fun i => by ring_nf
    simp only [this]
    push_cast; ring
  set q : ℝ := ‖s * (s + 1)‖ ^ 2 with hq
  have hq_le : q ≤ 9 / 4 * A ^ 2 := by
    rw [hq, norm_mul, mul_pow]
    have h0 := hnsj 0
    have h1 := hnsj 1
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
    rw [h0, h1]
    have : (μ + 1) ^ 2 ≤ 1 / 4 := by nlinarith
    have : μ ^ 2 ≤ 9 / 16 := by nlinarith
    rw [hA]; nlinarith [sq_nonneg t]
  have hq0 : 0 < q := by
    rw [hq]; have := mul_ne_zero (hsj 0) (hsj 1)
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at this
    positivity
  set p2 : ℝ := ‖∏ j ∈ Finset.range (n - 1), (s + ((j + 2 : ℕ) : ℂ))‖ ^ 2 with hp2
  have hp2_ge : A ^ (n - 1) ≤ p2 := by
    rw [hp2, norm_prod, ← Finset.prod_pow]
    rw [show A ^ (n - 1) = ∏ _j ∈ Finset.range (n - 1), A by simp]
    apply Finset.prod_le_prod (fun _ _ => hA0.le)
    intro j _
    rw [hnsj, hA]
    have : (1 : ℝ) / 2 ≤ μ + ((j + 2 : ℕ) : ℝ) := by push_cast; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    nlinarith
  -- the identity for |f|²
  set N := ‖E * Q ^ n / (Γw ^ n * C ^ r1 * S ^ r2) / P‖ with hN
  set D := ‖Γw‖ ^ (2 * n) * ‖C‖ ^ (2 * r1) * ‖S‖ ^ (2 * r2) with hD
  set Y := 8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hDpos : 0 < D := by
    have h1 : 0 < (Real.pi * A) ^ n := by positivity
    have h2 : 0 < Y * D := lt_of_lt_of_le h1 hK
    exact pos_of_mul_pos_right h2 hY0
  have hPn : 0 < ‖P‖ := norm_pos_iff.mpr hPne
  have hNe : N = ‖E‖ * ‖Q‖ ^ n / (‖Γw‖ ^ n * ‖C‖ ^ r1 * ‖S‖ ^ r2 * ‖P‖) := by
    rw [hN, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
      div_div]
  set B := ‖Γw‖ ^ n * ‖C‖ ^ r1 * ‖S‖ ^ r2 with hB
  have hD' : D = B ^ 2 := by
    rw [hD, hB]; ring
  have hD'pos : 0 < B := by
    rcases (show 0 ≤ B by positivity).lt_or_eq with h | h
    · exact h
    · rw [hD', ← h] at hDpos; norm_num at hDpos
  have hid : N ^ 2 * D * ‖P‖ ^ 2 = ‖E‖ ^ 2 * (‖Q‖ ^ 2) ^ n := by
    rw [hNe, hD']
    have h1 : B ≠ 0 := hD'pos.ne'
    have h2 : ‖P‖ ≠ 0 := hPn.ne'
    field_simp
    ring
  have hQq : ‖Q‖ ^ 2 = q := by rw [hQe]
  have hPq : ‖P‖ ^ 2 = q * p2 := by rw [hPe, norm_mul, mul_pow]
  rw [hQq, hPq] at hid
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk' : n - 1 = k := by omega
  rw [hk'] at hp2_ge
  have hid2 : N ^ 2 * D * p2 = ‖E‖ ^ 2 * q ^ k := by
    have h3 : q * (N ^ 2 * D * p2) = q * (‖E‖ ^ 2 * q ^ k) := by
      have h4 : q ^ n = q ^ k * q := by rw [hk, pow_succ]
      rw [h4] at hid; linear_combination hid
    exact mul_left_cancel₀ hq0.ne' h3
  have hE2 : ‖E‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg E) hE1
  have hK' : Real.pi ^ n * A * A ^ k ≤ Y * D := by
    have h5 : (Real.pi * A) ^ n = Real.pi ^ n * A * A ^ k := by rw [mul_pow, hk, pow_succ]; ring
    rw [← h5]; exact hK
  exact real_chain n k r1 (by omega) (by omega) t (N ^ 2) D p2 q (‖E‖ ^ 2) A Y (by positivity) hDpos
    hq0 (by positivity) hE2 hA0 hA hY hid2 hp2_ge hq_le hK'

/-- The modulus of the kernel on the line, for `|t| ≤ 1/2`. -/
private theorem norm_sq_near (n r1 r2 : ℕ) (hn : r1 + 2 * r2 = n) (hn2 : 2 ≤ n) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    ‖(Complex.Gammaℝ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ r1 *
          Complex.Gammaℂ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ r2) /
        ((Complex.Gammaℝ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ r1 *
            Complex.Gammaℂ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ r2) *
          ∏ j ∈ Finset.range (n + 1), ((((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ)))‖ ^ 2
        ≤ 1600 ^ n := by
  set μ : ℝ := -1 / 2 - 1 / (2 * (n : ℝ)) with hμ
  obtain ⟨hμ1, hμ2⟩ := mu_bounds n hn2
  rw [← hμ] at hμ1 hμ2
  obtain ⟨hcos, hsin⟩ := mu_trig μ hμ1 hμ2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set s : ℂ := (μ : ℂ) + (t : ℂ) * I with hs
  have hsint : ∀ k : ℤ, s ≠ (k : ℂ) := by
    intro k h; have := congrArg Complex.re h; simp [hs] at this; exact mu_not_int μ hμ1 hμ2 k this
  have hsj : ∀ j : ℕ, s + (j : ℂ) ≠ 0 := by
    intro j h; exact hsint (-(j : ℤ)) (by push_cast; linear_combination h)
  have hx : 2 * (n : ℝ) * (3 / 2 - (μ + ((2 : ℕ) : ℝ))) = 1 := by
    rw [hμ]; push_cast; field_simp; ring
  have hK := (LarsenShiftedCarmichael.p246t_kmod n r1 r2 2 hn hn2 μ hx hcos hsin t).2 ht
  rw [← hs] at hK
  have hR := LarsenShiftedCarmichael.p246t_refl n r1 r2 2 hn s hsint
  rw [div_mul_eq_div_div, hR]
  -- names
  set E := Complex.exp ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s) with hE
  set Q := ∏ j ∈ Finset.range 2, (s + (j : ℂ)) with hQ
  set P := ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) with hP
  set Γw := Complex.Gamma (s + ((2 : ℕ) : ℂ)) with hΓw
  set C := 2 * Complex.cos ((Real.pi : ℂ) * s / 2) with hC
  set S := 2 * Complex.sin ((Real.pi : ℂ) * s) with hS
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hsj j)
  set A : ℝ := 1 / 4 + t ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    have h := abs_nonneg t
    rw [← sq_abs]; nlinarith
  -- |E| ≤ 1
  have hE1 : ‖E‖ ≤ 1 := by
    rw [hE, Complex.norm_exp]
    have : ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s).re = n * Real.log (2 * Real.pi) * μ := by
      simp [hs]
    rw [this, Real.exp_le_one_iff]
    have hL : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    have : (n : ℝ) * Real.log (2 * Real.pi) * μ = -((n : ℝ) * Real.log (2 * Real.pi) * (-μ)) := by ring
    rw [this]; apply neg_nonpos.mpr; apply mul_nonneg (by positivity); linarith
  -- norms of s + j
  have hnsj : ∀ j : ℕ, ‖s + (j : ℂ)‖ ^ 2 = (μ + j) ^ 2 + t ^ 2 := by
    intro j
    have : s + (j : ℂ) = ((μ + j : ℝ) : ℂ) + (t : ℂ) * I := by rw [hs]; push_cast; ring
    rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  -- Q and P
  have hQe : Q = s * (s + 1) := by
    rw [hQ]; simp [Finset.prod_range_succ]
  have hPe : P = s * (s + 1) * ∏ j ∈ Finset.range (n - 1), (s + ((j + 2 : ℕ) : ℂ)) := by
    rw [hP]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show k + 1 + 1 = k + 2 by omega, Finset.prod_range_succ', Finset.prod_range_succ',
      show k + 1 - 1 = k by omega]
    simp only [Nat.cast_zero, add_zero, Nat.cast_one]
    have : ∀ i : ℕ, s + ((i + 1 + 1 : ℕ) : ℂ) = s + ((i + 2 : ℕ) : ℂ) := fun i => by ring_nf
    simp only [this]
    push_cast; ring
  set q : ℝ := ‖s * (s + 1)‖ ^ 2 with hq
  have hq_le : q ≤ 1 := by
    rw [hq, norm_mul, mul_pow]
    have h0 := hnsj 0
    have h1 := hnsj 1
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
    rw [h0, h1]
    have a1 : (μ + 1) ^ 2 ≤ 1 / 4 := by nlinarith
    have a2 : μ ^ 2 ≤ 9 / 16 := by nlinarith
    have a3 : μ ^ 2 + t ^ 2 ≤ 1 := by linarith
    have a4 : (μ + 1) ^ 2 + t ^ 2 ≤ 1 := by linarith
    exact mul_le_one₀ a3 (by positivity) a4
  have hq0 : 0 < q := by
    rw [hq]; have := mul_ne_zero (hsj 0) (hsj 1)
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at this
    positivity
  set p2 : ℝ := ‖∏ j ∈ Finset.range (n - 1), (s + ((j + 2 : ℕ) : ℂ))‖ ^ 2 with hp2
  have hp2_ge : 1 ≤ p2 := by
    rw [hp2, norm_prod, ← Finset.prod_pow]
    rw [show (1 : ℝ) = ∏ _j ∈ Finset.range (n - 1), (1 : ℝ) by simp]
    apply Finset.prod_le_prod (fun _ _ => zero_le_one)
    intro j _
    rw [hnsj]
    have : (1 : ℝ) ≤ μ + ((j + 2 : ℕ) : ℝ) := by push_cast; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    nlinarith [sq_nonneg t]
  -- the identity for |f|²
  set N := ‖E * Q ^ n / (Γw ^ n * C ^ r1 * S ^ r2) / P‖ with hN
  set D := ‖Γw‖ ^ (2 * n) * ‖C‖ ^ (2 * r1) * ‖S‖ ^ (2 * r2) with hD
  have hDpos : 0 < D := by
    have h2 : 0 < 400 ^ n * 4 ^ r1 * D := lt_of_lt_of_le one_pos hK
    exact pos_of_mul_pos_right h2 (by positivity)
  have hPn : 0 < ‖P‖ := norm_pos_iff.mpr hPne
  have hNe : N = ‖E‖ * ‖Q‖ ^ n / (‖Γw‖ ^ n * ‖C‖ ^ r1 * ‖S‖ ^ r2 * ‖P‖) := by
    rw [hN, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
      div_div]
  set B := ‖Γw‖ ^ n * ‖C‖ ^ r1 * ‖S‖ ^ r2 with hB
  have hD' : D = B ^ 2 := by
    rw [hD, hB]; ring
  have hD'pos : 0 < B := by
    rcases (show 0 ≤ B by positivity).lt_or_eq with h | h
    · exact h
    · rw [hD', ← h] at hDpos; norm_num at hDpos
  have hid : N ^ 2 * D * ‖P‖ ^ 2 = ‖E‖ ^ 2 * (‖Q‖ ^ 2) ^ n := by
    rw [hNe, hD']
    have h1 : B ≠ 0 := hD'pos.ne'
    have h2 : ‖P‖ ≠ 0 := hPn.ne'
    field_simp
    ring
  have hQq : ‖Q‖ ^ 2 = q := by rw [hQe]
  have hPq : ‖P‖ ^ 2 = q * p2 := by rw [hPe, norm_mul, mul_pow]
  rw [hQq, hPq] at hid
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hid2 : N ^ 2 * D * p2 = ‖E‖ ^ 2 * q ^ k := by
    have h3 : q * (N ^ 2 * D * p2) = q * (‖E‖ ^ 2 * q ^ k) := by
      have h4 : q ^ n = q ^ k * q := by rw [hk, pow_succ]
      rw [h4] at hid; linear_combination hid
    exact mul_left_cancel₀ hq0.ne' h3
  have hE2 : ‖E‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg E) hE1
  have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq_le
  have hX0 : 0 ≤ N ^ 2 := by positivity
  have h400 : (400 : ℝ) ^ n * 4 ^ r1 ≤ 1600 ^ n := by
    have a1 : (4 : ℝ) ^ r1 ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (400 : ℝ) ^ n * 4 ^ r1 ≤ 400 ^ n * 4 ^ n := by gcongr
      _ = 1600 ^ n := by rw [← mul_pow]; norm_num
  calc N ^ 2 ≤ N ^ 2 * p2 := le_mul_of_one_le_right hX0 hp2_ge
    _ ≤ N ^ 2 * p2 * (400 ^ n * 4 ^ r1 * D) := le_mul_of_one_le_right (by positivity) hK
    _ = 400 ^ n * 4 ^ r1 * (N ^ 2 * D * p2) := by ring
    _ = 400 ^ n * 4 ^ r1 * (‖E‖ ^ 2 * q ^ k) := by rw [hid2]
    _ ≤ 400 ^ n * 4 ^ r1 * (1 * 1) := by gcongr
    _ ≤ 1600 ^ n := by linarith

private lemma rpow_nat (n k : ℕ) : ((n : ℝ) + 1) ^ ((k : ℝ) * ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ (k * (n + 1)) := by
  rw [← Real.rpow_natCast]; push_cast; ring_nf

private lemma num3 (n : ℕ) (hn2 : 2 ≤ n) :
    6 * 18 ^ n * Real.exp 12 ≤ ((n : ℝ) + 1) ^ (12 * (n + 1)) ∧ (1600 : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ (12 * (n + 1)) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have a : (3 : ℝ) ^ (12 * (n + 1)) ≤ ((n : ℝ) + 1) ^ (12 * (n + 1)) := pow_le_pow_left₀ (by norm_num) h3 _
  have b : (3 : ℝ) ^ (12 * (n + 1)) = 531441 * 531441 ^ n := by rw [pow_mul, pow_succ]; norm_num; ring
  have he : Real.exp 12 ≤ 531441 := by
    have h1 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    rw [h1]
    calc Real.exp 1 ^ 12 ≤ 3 ^ 12 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 12
      _ = 531441 := by norm_num
  have c : (6 : ℝ) * 18 ^ n ≤ 531441 ^ n := by
    have c1 : (6 : ℝ) ≤ 6 ^ n := le_self_pow₀ (by norm_num) (by omega)
    have c2 : (6 : ℝ) ^ n * 18 ^ n ≤ 531441 ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    nlinarith [pow_pos (show (0 : ℝ) < 18 by norm_num) n]
  have d : (1600 : ℝ) ^ n ≤ 531441 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have e0 : (0 : ℝ) ≤ 531441 ^ n := by positivity
  constructor
  · calc 6 * 18 ^ n * Real.exp 12 ≤ 531441 ^ n * 531441 := by
          gcongr
      _ = 531441 * 531441 ^ n := by ring
      _ ≤ _ := by rw [← b]; exact a
  · nlinarith

end P246iGsmallmu

open NumberField.InfinitePlace in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_gsmallmu (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (t : ℝ)
    (ht : |t| ≤ 4 * ((n : ℝ) + 1) ^ 2) :
    ‖((Complex.Gammaℝ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))‖ ≤ ((n : ℝ) + 1) ^ (6 * ((n : ℝ) + 1)) := by
  have hn' : nrRealPlaces K + 2 * nrComplexPlaces K = n := by
    rw [← hn]; exact card_add_two_mul_card_eq_rank K
  set F := ((Complex.Gammaℝ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ)))) with hF
  set a6 : ℝ := ((n : ℝ) + 1) ^ (6 * ((n : ℝ) + 1)) with ha6
  have ha6' : a6 = ((n : ℝ) + 1) ^ (6 * (n + 1)) := by
    rw [ha6]; exact_mod_cast P246iGsmallmu.rpow_nat n 6
  have ha6pos : 0 < a6 := by rw [ha6']; positivity
  obtain ⟨hA, hB⟩ := P246iGsmallmu.num3 n hn2
  have hsq : ‖F‖ ^ 2 ≤ a6 ^ 2 := by
    rw [ha6', ← pow_mul, show 6 * (n + 1) * 2 = 12 * (n + 1) by ring]
    rcases le_or_gt (1 / 2) |t| with h | h
    · have h1 := P246iGsmallmu.norm_sq_le n _ _ hn' hn2 t h
      rw [← hF] at h1
      have ht2 : 1 / 4 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
      have hexp : Real.exp (3 / t ^ 2) ≤ Real.exp 12 := by
        apply Real.exp_le_exp.mpr; rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : ‖F‖ ^ 2 * |t| ≤ 3 * 18 ^ n * Real.exp 12 := h1.trans (by gcongr)
      have h3 : ‖F‖ ^ 2 ≤ 6 * 18 ^ n * Real.exp 12 := by
        have : ‖F‖ ^ 2 * (1 / 2) ≤ ‖F‖ ^ 2 * |t| := mul_le_mul_of_nonneg_left h (by positivity)
        linarith
      linarith
    · have h1 := P246iGsmallmu.norm_sq_near n _ _ hn' hn2 t h.le
      rw [← hF] at h1
      linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg F) ha6pos.le two_ne_zero).mp hsq
