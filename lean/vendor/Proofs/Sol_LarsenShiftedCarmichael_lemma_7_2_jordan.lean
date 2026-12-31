/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_7_2_jordan`, Prove2Me theorem 271e4d32-5d06-54f5-a6f8-28e2f739a1eb
  https://prove2.me/theorems/271e4d32-5d06-54f5-a6f8-28e2f739a1eb
Submission f3e9dc46-4696-442a-b7dc-e3e717468b61 by vincentmele,
  submitted 2026-12-28 01:19 UTC, accepted 2026-12-28 01:20 UTC.
Statement by vincentmele, published 2026-12-27 18:47 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_2_jordan`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

/-- `1 - cos (2π u) ≥ 8 ‖u‖²`. -/
private theorem p246d_one_sub_cos (u : ℝ) : 8 * distNearestInt u ^ 2 ≤ 1 - Real.cos (2 * Real.pi * u) := by
  set v : ℝ := u - (round u : ℝ) with hv
  have hvabs : |v| ≤ 1 / 2 := abs_sub_round u
  have hdist : distNearestInt u = |v| := rfl
  have hcos : Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * v) := by
    have : 2 * Real.pi * u = 2 * Real.pi * v + (round u : ℤ) * (2 * Real.pi) := by
      rw [hv]; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hsin : 2 * |v| ≤ Real.sin (Real.pi * |v|) := by
    have h1 : 0 ≤ Real.pi * |v| := by positivity
    have h2 : Real.pi * |v| ≤ Real.pi / 2 := by
      have := Real.pi_pos
      nlinarith
    have := Real.mul_le_sin h1 h2
    have e : 2 / Real.pi * (Real.pi * |v|) = 2 * |v| := by
      field_simp
    linarith
  have hc : Real.cos (2 * Real.pi * v) = 1 - 2 * Real.sin (Real.pi * |v|) ^ 2 := by
    have : Real.cos (2 * Real.pi * v) = Real.cos (2 * (Real.pi * |v|)) := by
      rw [← Real.cos_abs (2 * Real.pi * v)]
      congr 1
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      norm_num; ring
    rw [this, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hcos, hc, hdist]
  have h3 : (2 * |v|) ^ 2 ≤ Real.sin (Real.pi * |v|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  nlinarith [sq_abs v]

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_2_jordan (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (u : ℝ) :
    ‖((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase u‖ ≤ Real.exp (-(8 * ε * (1 - ε) * distNearestInt u ^ 2)) := by
  have hn : ‖((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase u‖ ^ 2
      = 1 - 2 * ε * (1 - ε) * (1 - Real.cos (2 * Real.pi * u)) := by
    have he : ephase u = ((Real.cos (2 * Real.pi * u) : ℝ) : ℂ) + ((Real.sin (2 * Real.pi * u) : ℝ) : ℂ) * Complex.I := by
      unfold ephase
      rw [show (2 * Real.pi * Complex.I * (u : ℂ)) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [he, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination ε ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  have hd := p246d_one_sub_cos u
  set d := distNearestInt u
  have hε : 0 ≤ ε * (1 - ε) := mul_nonneg h₀ (by linarith)
  have hsq : ‖((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase u‖ ^ 2
      ≤ Real.exp (-(8 * ε * (1 - ε) * d ^ 2)) ^ 2 := by
    rw [hn, ← Real.exp_nat_mul]
    have h1 : 1 - 2 * ε * (1 - ε) * (1 - Real.cos (2 * Real.pi * u)) ≤ 1 - 16 * ε * (1 - ε) * d ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hd hε]
    have h2 := Real.add_one_le_exp (-(16 * ε * (1 - ε) * d ^ 2))
    have h3 : ((2 : ℕ) : ℝ) * -(8 * ε * (1 - ε) * d ^ 2) = -(16 * ε * (1 - ε) * d ^ 2) := by
      push_cast; ring
    rw [h3]
    linarith
  exact le_of_sq_le_sq (by simpa using hsq) (Real.exp_pos _).le
