/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_gsmallnu`, Prove2Me theorem dac682db-7f84-56d6-994f-76d1c33c6550
  https://prove2.me/theorems/dac682db-7f84-56d6-994f-76d1c33c6550
Submission 08a11dc0-243c-4905-8492-820f957b8c21 by vincentmele,
  submitted 2026-12-30 10:58 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 09:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_gsmallnu`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246t_refl
import Theorems.Thm_LarsenShiftedCarmichael_p246t_kmod

/-!
# The gamma kernel on `Re s = ν = 1/2 - 1/(2n)` is bounded for `|t| ≤ 4(n+1)²`

By `p246t_refl` (with `m = 1`), `|f|² D = |e^{nLs}|² |s|^{2(n-1)}` with `D` as in `p246t_kmod` and
`|e^{nLs}|² = (2π)^{n-1}`.
* `1/2 ≤ |t|`: `p246t_kmod` (a) gives `|f|² |t| ≤ 3 · 18^n e^{3/t²}`, hence `|f|² ≤ 6 · 18^n e^{12}`.
* `|t| ≤ 1/2`: `p246t_kmod` (b) and `|s|² ≤ 1/2` give `|f|² ≤ 400^n 4^{r₁} 7^{n-1} ≤ 11200^n`.
Both are at most `((n+1)^{6(n+1)})² ≥ 3^{12(n+1)}`.
-/

open Complex NumberField.InfinitePlace

namespace P246iGsmallnu

private lemma nu_bounds (n : ℕ) (hn2 : 2 ≤ n) :
    1 / 4 ≤ (1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) ∧ (1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) < 1 / 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h1 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have h2 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  constructor <;> linarith

private lemma nu_trig (ν : ℝ) (h1 : 1 / 4 ≤ ν) (h2 : ν < 1 / 2) :
    1 / 16 ≤ Real.cos (Real.pi * ν / 2) ^ 2 ∧ 1 / 4 ≤ Real.sin (Real.pi * ν) ^ 2 := by
  have hpi := Real.pi_pos
  constructor
  · have e : Real.cos (Real.pi * ν / 2) = Real.sin (Real.pi * (1 - ν) / 2) := by
      rw [← Real.sin_pi_div_two_sub]; ring_nf
    have hj := Real.mul_le_sin (x := Real.pi * (1 - ν) / 2) (by nlinarith) (by nlinarith)
    have : 2 / Real.pi * (Real.pi * (1 - ν) / 2) = 1 - ν := by field_simp
    rw [this] at hj
    rw [e]; nlinarith
  · have hj := Real.mul_le_sin (x := Real.pi * ν) (by nlinarith) (by nlinarith)
    have : 2 / Real.pi * (Real.pi * ν) = 2 * ν := by field_simp
    rw [this] at hj
    nlinarith

private lemma nu_not_int (ν : ℝ) (h1 : 1 / 4 ≤ ν) (h2 : ν < 1 / 2) : ∀ j : ℤ, ν ≠ (j : ℝ) := by
  intro j h
  have a : (0 : ℝ) < j := by rw [← h]; linarith
  have b : (j : ℝ) < 1 := by rw [← h]; linarith
  have a' : (0 : ℤ) < j := by exact_mod_cast a
  have b' : j < 1 := by exact_mod_cast b
  omega

/-- The real-number bookkeeping behind `norm_sq_le`. -/
private lemma real_chain (n k r1 : ℕ) (hk : n = k + 1) (hr1 : r1 ≤ n) (t X D q e2 A Y : ℝ)
    (hX : 0 ≤ X) (hD : 0 < D) (hq : 0 ≤ q) (he0 : 0 ≤ e2) (he1 : e2 ≤ (2 * Real.pi) ^ k)
    (hA0 : 0 < A) (hA : A = 1 / 4 + t ^ 2)
    (hY : Y = 8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2))
    (hid : X * D = e2 * q ^ k) (hqA : q ≤ A) (hK : Real.pi ^ n * A * A ^ k ≤ Y * D) :
    X * |t| ≤ 3 * 18 ^ n * Real.exp (3 / t ^ 2) := by
  have hpi := Real.pi_pos
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hAk : 0 < A ^ k := by positivity
  have hpik : 0 < Real.pi ^ k := by positivity
  have step3 : X * D ≤ (2 * Real.pi) ^ k * A ^ k := by
    rw [hid]; exact mul_le_mul he1 (pow_le_pow_left₀ hq hqA k) (by positivity) (by positivity)
  have step5 : X * (Real.pi * A) ≤ Y * 2 ^ k := by
    have h1 : X * (Real.pi ^ n * A * A ^ k) ≤ X * (Y * D) := mul_le_mul_of_nonneg_left hK hX
    have h2 : X * (Y * D) ≤ Y * ((2 * Real.pi) ^ k * A ^ k) := by
      rw [show X * (Y * D) = Y * (X * D) by ring]
      exact mul_le_mul_of_nonneg_left step3 hY0
    have h3 : X * (Real.pi * A) * (Real.pi ^ k * A ^ k) ≤ Y * 2 ^ k * (Real.pi ^ k * A ^ k) := by
      calc X * (Real.pi * A) * (Real.pi ^ k * A ^ k) = X * (Real.pi ^ n * A * A ^ k) := by
            rw [hk, pow_succ]; ring
        _ ≤ Y * ((2 * Real.pi) ^ k * A ^ k) := h1.trans h2
        _ = Y * 2 ^ k * (Real.pi ^ k * A ^ k) := by rw [mul_pow]; ring
    exact le_of_mul_le_mul_right h3 (by positivity)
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
  have h8 : (8 : ℝ) ^ r1 * 2 ^ k ≤ 18 ^ n := by
    have a1 : (8 : ℝ) ^ r1 ≤ 8 ^ n := pow_le_pow_right₀ (by norm_num) hr1
    have a2 : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have a3 : (16 : ℝ) ^ n ≤ 18 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    calc (8 : ℝ) ^ r1 * 2 ^ k ≤ 8 ^ n * 2 ^ n := mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = 16 ^ n := by rw [← mul_pow]; norm_num
      _ ≤ 18 ^ n := a3
  have hex := Real.exp_pos (3 / t ^ 2)
  have hfin : X * Real.pi * rA ≤ 3 * 18 ^ n * Real.exp (3 / t ^ 2) := by
    have h1 : X * (Real.pi * rA) * rA ≤ (3 * (8 ^ r1 * 2 ^ k) * Real.exp (3 / t ^ 2)) * rA := by
      calc X * (Real.pi * rA) * rA = X * (Real.pi * A) := by rw [← hrAA]; ring
        _ ≤ Y * 2 ^ k := step5
        _ = 8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2) * 2 ^ k := by rw [hY]
        _ ≤ 8 ^ r1 * (3 * rA) * Real.exp (3 / t ^ 2) * 2 ^ k := by gcongr
        _ = (3 * (8 ^ r1 * 2 ^ k) * Real.exp (3 / t ^ 2)) * rA := by ring
    have h2 := le_of_mul_le_mul_right h1 hrA0
    calc X * Real.pi * rA = X * (Real.pi * rA) := by ring
      _ ≤ 3 * (8 ^ r1 * 2 ^ k) * Real.exp (3 / t ^ 2) := h2
      _ ≤ 3 * 18 ^ n * Real.exp (3 / t ^ 2) := by gcongr
  calc X * |t| ≤ X * Real.pi * rA := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hX
        calc |t| = 1 * |t| := by ring
          _ ≤ Real.pi * rA := mul_le_mul (by linarith [Real.pi_gt_three]) htA (abs_nonneg t) (by positivity)
    _ ≤ _ := hfin

/-- The modulus of the kernel on the line, for `|t| ≥ 1/2`. -/
private theorem norm_sq_le (n r1 r2 : ℕ) (hn : r1 + 2 * r2 = n) (hn2 : 2 ≤ n) (t : ℝ) (ht : 1 / 2 ≤ |t|) :
    ‖(Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ r1 *
          Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ r2) /
        ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ r1 *
            Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ r2) *
          (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2
        * |t| ≤ 3 * 18 ^ n * Real.exp (3 / t ^ 2) := by
  set ν : ℝ := 1 / 2 - 1 / (2 * (n : ℝ)) with hν
  obtain ⟨hν1, hν2⟩ := nu_bounds n hn2
  rw [← hν] at hν1 hν2
  obtain ⟨hcos, hsin⟩ := nu_trig ν hν1 hν2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set s : ℂ := (ν : ℂ) + (t : ℂ) * I with hs
  have hsint : ∀ k : ℤ, s ≠ (k : ℂ) := by
    intro k h; have := congrArg Complex.re h; simp [hs] at this; exact nu_not_int ν hν1 hν2 k this
  have hs0 : s ≠ 0 := by
    intro h; exact hsint 0 (by rw [h]; simp)
  have hx : 2 * (n : ℝ) * (3 / 2 - (ν + ((1 : ℕ) : ℝ))) = 1 := by
    rw [hν]; push_cast; field_simp; ring
  have hK := (LarsenShiftedCarmichael.p246t_kmod n r1 r2 1 hn hn2 ν hx hcos hsin t).1 ht
  rw [← hs] at hK
  have hR := LarsenShiftedCarmichael.p246t_refl n r1 r2 1 hn s hsint
  rw [div_mul_eq_div_div, hR]
  set E := Complex.exp ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s) with hE
  set Q := ∏ j ∈ Finset.range 1, (s + (j : ℂ)) with hQ
  set Γw := Complex.Gamma (s + ((1 : ℕ) : ℂ)) with hΓw
  set C := 2 * Complex.cos ((Real.pi : ℂ) * s / 2) with hC
  set S := 2 * Complex.sin ((Real.pi : ℂ) * s) with hS
  set A : ℝ := 1 / 4 + t ^ 2 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hE2 : ‖E‖ ^ 2 ≤ (2 * Real.pi) ^ k := by
    rw [hE, Complex.norm_exp, ← Real.exp_nat_mul]
    have : ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s).re = n * Real.log (2 * Real.pi) * ν := by
      simp [hs]
    rw [this, ← Real.exp_log (show (0 : ℝ) < 2 * Real.pi by positivity), ← Real.exp_nat_mul,
      Real.exp_log (by positivity)]
    apply le_of_eq; congr 1
    rw [hν]; have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hkR : (k : ℝ) = n - 1 := by rw [hk]; push_cast; ring
    rw [hkR]; field_simp; ring
  have hQe : Q = s := by rw [hQ]; simp
  set q : ℝ := ‖s‖ ^ 2 with hq
  have hq_le : q ≤ A := by
    have : s = ((ν : ℝ) : ℂ) + (t : ℂ) * I := hs
    rw [hq, this, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, hA]; nlinarith
  have hq0 : 0 < q := by rw [hq]; positivity
  set N := ‖E * Q ^ n / (Γw ^ n * C ^ r1 * S ^ r2) / s‖ with hN
  set D := ‖Γw‖ ^ (2 * n) * ‖C‖ ^ (2 * r1) * ‖S‖ ^ (2 * r2) with hD
  set Y := 8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hDpos : 0 < D := by
    have h1 : 0 < (Real.pi * A) ^ n := by positivity
    have h2 : 0 < Y * D := lt_of_lt_of_le h1 hK
    exact pos_of_mul_pos_right h2 hY0
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hNe : N = ‖E‖ * ‖Q‖ ^ n / (‖Γw‖ ^ n * ‖C‖ ^ r1 * ‖S‖ ^ r2 * ‖s‖) := by
    rw [hN, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
      div_div]
  set B := ‖Γw‖ ^ n * ‖C‖ ^ r1 * ‖S‖ ^ r2 with hB
  have hD' : D = B ^ 2 := by rw [hD, hB]; ring
  have hBpos : 0 < B := by
    rcases (show 0 ≤ B by positivity).lt_or_eq with h | h
    · exact h
    · rw [hD', ← h] at hDpos; norm_num at hDpos
  have hid : N ^ 2 * D * ‖s‖ ^ 2 = ‖E‖ ^ 2 * (‖s‖ ^ 2) ^ n := by
    rw [hNe, hD', hQe]
    have h1 : B ≠ 0 := hBpos.ne'
    have h2 : ‖s‖ ≠ 0 := hsn.ne'
    field_simp
    ring
  rw [← hq] at hid
  have hid2 : N ^ 2 * D = ‖E‖ ^ 2 * q ^ k := by
    have h3 : q * (N ^ 2 * D) = q * (‖E‖ ^ 2 * q ^ k) := by
      have h4 : q ^ n = q ^ k * q := by rw [hk, pow_succ]
      rw [h4] at hid; linear_combination hid
    exact mul_left_cancel₀ hq0.ne' h3
  have hK' : Real.pi ^ n * A * A ^ k ≤ Y * D := by
    have h5 : (Real.pi * A) ^ n = Real.pi ^ n * A * A ^ k := by rw [mul_pow, hk, pow_succ]; ring
    rw [← h5]; exact hK
  exact real_chain n k r1 hk (by omega) t (N ^ 2) D q (‖E‖ ^ 2) A Y (by positivity) hDpos
    hq0.le (by positivity) hE2 hA0 hA hY hid2 hq_le hK'

/-- The modulus of the kernel on the line, for `|t| ≤ 1/2`. -/
private theorem norm_sq_near (n r1 r2 : ℕ) (hn : r1 + 2 * r2 = n) (hn2 : 2 ≤ n) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    ‖(Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ r1 *
          Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ r2) /
        ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ r1 *
            Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ r2) *
          (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2
        ≤ 11200 ^ n := by
  set ν : ℝ := 1 / 2 - 1 / (2 * (n : ℝ)) with hν
  obtain ⟨hν1, hν2⟩ := nu_bounds n hn2
  rw [← hν] at hν1 hν2
  obtain ⟨hcos, hsin⟩ := nu_trig ν hν1 hν2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set s : ℂ := (ν : ℂ) + (t : ℂ) * I with hs
  have hsint : ∀ k : ℤ, s ≠ (k : ℂ) := by
    intro k h; have := congrArg Complex.re h; simp [hs] at this; exact nu_not_int ν hν1 hν2 k this
  have hs0 : s ≠ 0 := by
    intro h; exact hsint 0 (by rw [h]; simp)
  have hx : 2 * (n : ℝ) * (3 / 2 - (ν + ((1 : ℕ) : ℝ))) = 1 := by
    rw [hν]; push_cast; field_simp; ring
  have hK := (LarsenShiftedCarmichael.p246t_kmod n r1 r2 1 hn hn2 ν hx hcos hsin t).2 ht
  rw [← hs] at hK
  have hR := LarsenShiftedCarmichael.p246t_refl n r1 r2 1 hn s hsint
  rw [div_mul_eq_div_div, hR]
  set E := Complex.exp ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s) with hE
  set Q := ∏ j ∈ Finset.range 1, (s + (j : ℂ)) with hQ
  set Γw := Complex.Gamma (s + ((1 : ℕ) : ℂ)) with hΓw
  set C := 2 * Complex.cos ((Real.pi : ℂ) * s / 2) with hC
  set S := 2 * Complex.sin ((Real.pi : ℂ) * s) with hS
  set A : ℝ := 1 / 4 + t ^ 2 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hE2 : ‖E‖ ^ 2 ≤ (2 * Real.pi) ^ k := by
    rw [hE, Complex.norm_exp, ← Real.exp_nat_mul]
    have : ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s).re = n * Real.log (2 * Real.pi) * ν := by
      simp [hs]
    rw [this, ← Real.exp_log (show (0 : ℝ) < 2 * Real.pi by positivity), ← Real.exp_nat_mul,
      Real.exp_log (by positivity)]
    apply le_of_eq; congr 1
    rw [hν]; have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hkR : (k : ℝ) = n - 1 := by rw [hk]; push_cast; ring
    rw [hkR]; field_simp; ring
  have hQe : Q = s := by rw [hQ]; simp
  set q : ℝ := ‖s‖ ^ 2 with hq
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    have h := abs_nonneg t
    rw [← sq_abs]; nlinarith
  have hq_le : q ≤ A := by
    have : s = ((ν : ℝ) : ℂ) + (t : ℂ) * I := hs
    rw [hq, this, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, hA]; nlinarith
  have hq0 : 0 < q := by rw [hq]; positivity
  set N := ‖E * Q ^ n / (Γw ^ n * C ^ r1 * S ^ r2) / s‖ with hN
  set D := ‖Γw‖ ^ (2 * n) * ‖C‖ ^ (2 * r1) * ‖S‖ ^ (2 * r2) with hD
  have hDpos : 0 < D := by
    have h2 : 0 < 400 ^ n * 4 ^ r1 * D := lt_of_lt_of_le one_pos hK
    exact pos_of_mul_pos_right h2 (by positivity)
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hNe : N = ‖E‖ * ‖Q‖ ^ n / (‖Γw‖ ^ n * ‖C‖ ^ r1 * ‖S‖ ^ r2 * ‖s‖) := by
    rw [hN, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
      div_div]
  set B := ‖Γw‖ ^ n * ‖C‖ ^ r1 * ‖S‖ ^ r2 with hB
  have hD' : D = B ^ 2 := by rw [hD, hB]; ring
  have hBpos : 0 < B := by
    rcases (show 0 ≤ B by positivity).lt_or_eq with h | h
    · exact h
    · rw [hD', ← h] at hDpos; norm_num at hDpos
  have hid : N ^ 2 * D * ‖s‖ ^ 2 = ‖E‖ ^ 2 * (‖s‖ ^ 2) ^ n := by
    rw [hNe, hD', hQe]
    have h1 : B ≠ 0 := hBpos.ne'
    have h2 : ‖s‖ ≠ 0 := hsn.ne'
    field_simp
    ring
  rw [← hq] at hid
  have hid2 : N ^ 2 * D = ‖E‖ ^ 2 * q ^ k := by
    have h3 : q * (N ^ 2 * D) = q * (‖E‖ ^ 2 * q ^ k) := by
      have h4 : q ^ n = q ^ k * q := by rw [hk, pow_succ]
      rw [h4] at hid; linear_combination hid
    exact mul_left_cancel₀ hq0.ne' h3
  have hq1 : q ≤ 1 := by rw [hA] at hq_le; linarith
  have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1
  have h7 : (2 * Real.pi) ^ k ≤ 7 ^ k := pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d2]) k
  have hX0 : 0 ≤ N ^ 2 := by positivity
  have h400 : (400 : ℝ) ^ n * 4 ^ r1 * 7 ^ k ≤ 11200 ^ n := by
    have a1 : (4 : ℝ) ^ r1 ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have a2 : (7 : ℝ) ^ k ≤ 7 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (400 : ℝ) ^ n * 4 ^ r1 * 7 ^ k ≤ 400 ^ n * 4 ^ n * 7 ^ n := by gcongr
      _ = 11200 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
  calc N ^ 2 ≤ N ^ 2 * (400 ^ n * 4 ^ r1 * D) := le_mul_of_one_le_right hX0 hK
    _ = 400 ^ n * 4 ^ r1 * (N ^ 2 * D) := by ring
    _ = 400 ^ n * 4 ^ r1 * (‖E‖ ^ 2 * q ^ k) := by rw [hid2]
    _ ≤ 400 ^ n * 4 ^ r1 * (7 ^ k * 1) := by gcongr; exact hE2.trans h7
    _ ≤ 11200 ^ n := by linarith

private lemma rpow_nat (n k : ℕ) : ((n : ℝ) + 1) ^ ((k : ℝ) * ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ (k * (n + 1)) := by
  rw [← Real.rpow_natCast]; push_cast; ring_nf

private lemma num3 (n : ℕ) (hn2 : 2 ≤ n) :
    6 * 18 ^ n * Real.exp 12 ≤ ((n : ℝ) + 1) ^ (12 * (n + 1)) ∧ (11200 : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ (12 * (n + 1)) := by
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
  have d : (11200 : ℝ) ^ n ≤ 531441 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have e0 : (0 : ℝ) ≤ 531441 ^ n := by positivity
  constructor
  · calc 6 * 18 ^ n * Real.exp 12 ≤ 531441 ^ n * 531441 := by
          gcongr
      _ = 531441 * 531441 ^ n := by ring
      _ ≤ _ := by rw [← b]; exact a
  · nlinarith

end P246iGsmallnu

open NumberField.InfinitePlace in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_gsmallnu (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (t : ℝ)
    (ht : |t| ≤ 4 * ((n : ℝ) + 1) ^ 2) :
    ‖((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ ((n : ℝ) + 1) ^ (6 * ((n : ℝ) + 1)) := by
  have hn' : nrRealPlaces K + 2 * nrComplexPlaces K = n := by
    rw [← hn]; exact card_add_two_mul_card_eq_rank K
  set F := ((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I))) with hF
  set a6 : ℝ := ((n : ℝ) + 1) ^ (6 * ((n : ℝ) + 1)) with ha6
  have ha6' : a6 = ((n : ℝ) + 1) ^ (6 * (n + 1)) := by
    rw [ha6]; exact_mod_cast P246iGsmallnu.rpow_nat n 6
  have ha6pos : 0 < a6 := by rw [ha6']; positivity
  obtain ⟨hA, hB⟩ := P246iGsmallnu.num3 n hn2
  have hsq : ‖F‖ ^ 2 ≤ a6 ^ 2 := by
    rw [ha6', ← pow_mul, show 6 * (n + 1) * 2 = 12 * (n + 1) by ring]
    rcases le_or_gt (1 / 2) |t| with h | h
    · have h1 := P246iGsmallnu.norm_sq_le n _ _ hn' hn2 t h
      rw [← hF] at h1
      have ht2 : 1 / 4 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
      have hexp : Real.exp (3 / t ^ 2) ≤ Real.exp 12 := by
        apply Real.exp_le_exp.mpr; rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : ‖F‖ ^ 2 * |t| ≤ 3 * 18 ^ n * Real.exp 12 := h1.trans (by gcongr)
      have h3 : ‖F‖ ^ 2 ≤ 6 * 18 ^ n * Real.exp 12 := by
        have : ‖F‖ ^ 2 * (1 / 2) ≤ ‖F‖ ^ 2 * |t| := mul_le_mul_of_nonneg_left h (by positivity)
        linarith
      linarith
    · have h1 := P246iGsmallnu.norm_sq_near n _ _ hn' hn2 t h.le
      rw [← hF] at h1
      linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg F) ha6pos.le two_ne_zero).mp hsq
