/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246t_kphase`, Prove2Me theorem 6974597f-4894-5dda-84e7-e783ddcfe742
  https://prove2.me/theorems/6974597f-4894-5dda-84e7-e783ddcfe742
Submission c97c4b0c-48a4-49a0-9781-364ee742c7c3 by vincentmele,
  submitted 2026-12-30 10:32 UTC, accepted 2026-12-30 10:34 UTC.
Statement by vincentmele, published 2026-12-30 10:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 10:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246t_kphase`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_Zeta23_StirlingVert_digamma_stirling

/-!
# The phase of the reflected gamma kernel on a vertical line

With `s = σ + it`, `w = s + m`, `n = r₁ + 2r₂`, the quantity in the statement equals
`-n (ψ(w) - log t - iπ/2) + r₁ (π/2) (tan(πs/2) - i) - r₂ π (cot(πs) + i)`.
* `|ψ(w) - log t - iπ/2| ≤ 8/t` from the explicit Stirling bound for `ψ` and `log w = log|w| + i arg w`.
* `tan z - i = -i e^{iz}/cos z` and `cot z + i = e^{iz}/sin z`, with `|e^{iz}| = e^{-Im z}` and
  `|cos(a+ib)| ≥ |cos a| cosh b`, `|sin(a+ib)| ≥ |sin a| cosh b`: both are `O(e^{-πt})`.
-/

open Complex

namespace P246tKphase

private lemma digamma_phase {x t : ℝ} (hx : 0 < x) (hx1 : x ≤ 3 / 2) (ht : 1 ≤ t) :
    ‖Complex.digamma ((x : ℂ) + (t : ℂ) * I) -
        (((Real.log t : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)‖ ≤ 8 / t := by
  set w : ℂ := (x : ℂ) + (t : ℂ) * I with hw
  have hwre : w.re = x := by simp [hw]
  have hwim : w.im = t := by simp [hw]
  have ht0 : 0 < t := by linarith
  have hS := Zeta23.StirlingVert.digamma_stirling (w := w) (by rw [hwre]; exact hx)
    (by rw [hwim, abs_of_pos ht0]; linarith)
  rw [hwim] at hS
  have hnorm2 : ‖w‖ ^ 2 = x ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hw, Complex.normSq_add_mul_I]
  have htw : t ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w; rw [hwim, abs_of_pos ht0] at this; exact this
  have hwle : ‖w‖ ≤ t + x := by
    have h := norm_add_le (x : ℂ) ((t : ℂ) * I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hx, abs_of_pos ht0] at h
    linarith
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le ht0 htw
  have e1 : ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / t := by
    refine hS.trans ?_
    rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
  have e2 : ‖(1 / 2 : ℂ) / w‖ ≤ 1 / (2 * t) := by
    rw [norm_div]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this, div_le_div_iff₀ hwpos (by positivity)]; nlinarith
  have e3 : ‖Complex.log w - (((Real.log t : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)‖ ≤
      3 / (2 * t) + 3 / t := by
    have hsplit : Complex.log w - (((Real.log t : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) =
        ((Real.log ‖w‖ - Real.log t : ℝ) : ℂ) + ((Complex.arg w - Real.pi / 2 : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    gcongr ?_ + ?_
    · have h0 : 0 ≤ Real.log ‖w‖ - Real.log t := by
        have := Real.log_le_log ht0 htw; linarith
      rw [abs_of_nonneg h0, ← Real.log_div hwpos.ne' ht0.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hwpos ht0)
      have h2 : ‖w‖ / t - 1 ≤ x / t := by
        rw [div_sub_one ht0.ne']; gcongr; linarith
      have h3 : x / t ≤ 3 / (2 * t) := by
        rw [div_le_div_iff₀ ht0 (by positivity)]; nlinarith
      linarith
    · have harg : Complex.arg w = Real.arcsin (t / ‖w‖) := by
        rw [Complex.arg_of_re_nonneg (by rw [hwre]; exact hx.le), hwim]
      set v := t / ‖w‖ with hv
      have hv0 : 0 ≤ v := by positivity
      have hθ : Real.pi / 2 - Real.arcsin v = Real.arccos v :=
        (Real.arccos_eq_pi_div_two_sub_arcsin v).symm
      rw [harg, abs_sub_comm, hθ, abs_of_nonneg (Real.arccos_nonneg v)]
      have hsin : Real.sin (Real.arccos v) = x / ‖w‖ := by
        rw [Real.sin_arccos]
        have : 1 - v ^ 2 = (x / ‖w‖) ^ 2 := by
          rw [hv, div_pow, div_pow, hnorm2]
          have : x ^ 2 + t ^ 2 ≠ 0 := by positivity
          field_simp; ring
        rw [this, Real.sqrt_sq (by positivity)]
      have hle := Real.mul_le_sin (Real.arccos_nonneg v) (Real.arccos_le_pi_div_two.mpr hv0)
      rw [hsin] at hle
      have hpi := Real.pi_pos
      have hpi4 := Real.pi_lt_four
      have hθle : Real.arccos v ≤ Real.pi / 2 * (x / ‖w‖) := by
        have h5 : 2 / Real.pi * Real.arccos v * (Real.pi / 2) = Real.arccos v := by
          field_simp
        nlinarith
      have hxw : x / ‖w‖ ≤ x / t := div_le_div_of_nonneg_left hx.le ht0 htw
      have h6 : Real.pi / 2 * (x / t) ≤ 3 / t := by
        have h7 : Real.pi / 2 * x ≤ 3 := by nlinarith
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h7 ht0.le
      nlinarith
  have hsum : Complex.digamma w - (((Real.log t : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) =
      (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) +
        (Complex.log w - (((Real.log t : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)) - (1 / 2 : ℂ) / w := by
    ring
  rw [hsum]
  calc _ ≤ ‖(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) +
        (Complex.log w - (((Real.log t : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I))‖ +
          ‖(1 / 2 : ℂ) / w‖ := norm_sub_le _ _
    _ ≤ (3 / t + (3 / (2 * t) + 3 / t)) + 1 / (2 * t) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add e1 e3)
    _ = 8 / t := by field_simp; ring

private lemma re_cos (a b : ℝ) : (Complex.cos ((a : ℂ) + (b : ℂ) * I)).re = Real.cos a * Real.cosh b := by
  rw [Complex.cos_add_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.cosh_ofReal_re]

private lemma re_sin (a b : ℝ) : (Complex.sin ((a : ℂ) + (b : ℂ) * I)).re = Real.sin a * Real.cosh b := by
  rw [Complex.sin_add_mul_I]
  simp [Complex.mul_re, Complex.sin_ofReal_re, Complex.cosh_ofReal_re]

private lemma norm_exp_mul_I (a b : ℝ) : ‖Complex.exp (((a : ℂ) + (b : ℂ) * I) * I)‖ = Real.exp (-b) := by
  rw [Complex.norm_exp]; congr 1; simp

private lemma cosh_ge (b : ℝ) : Real.exp b / 2 ≤ Real.cosh b := by
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-b)]

/-- `|tan z - i| ≤ 2 e^{-2b} / |cos a|` for `z = a + ib`. -/
private lemma tan_sub_I (a b : ℝ) (hc : 0 < |Real.cos a|) :
    ‖Complex.sin ((a : ℂ) + (b : ℂ) * I) / Complex.cos ((a : ℂ) + (b : ℂ) * I) - I‖ ≤
      2 * Real.exp (-b) / (|Real.cos a| * Real.exp b) := by
  set z : ℂ := (a : ℂ) + (b : ℂ) * I with hz
  have hcz : |Real.cos a| * Real.cosh b ≤ ‖Complex.cos z‖ := by
    have := Complex.abs_re_le_norm (Complex.cos z)
    rw [hz, re_cos, abs_mul, abs_of_pos (Real.cosh_pos b)] at this; exact this
  have hcpos : 0 < ‖Complex.cos z‖ := lt_of_lt_of_le (mul_pos hc (Real.cosh_pos b)) hcz
  have hc0 : Complex.cos z ≠ 0 := norm_pos_iff.mp hcpos
  have hid : Complex.sin z / Complex.cos z - I = -I * Complex.exp (z * I) / Complex.cos z := by
    rw [Complex.exp_mul_I, eq_div_iff hc0, sub_mul, div_mul_cancel₀ _ hc0]
    linear_combination (Complex.sin z) * Complex.I_sq
  rw [hid, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, hz, norm_exp_mul_I, ← hz]
  rw [div_le_div_iff₀ hcpos (by positivity)]
  have h1 := cosh_ge b
  have h2 : |Real.cos a| * (Real.exp b / 2) ≤ ‖Complex.cos z‖ :=
    le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hcz
  nlinarith [Real.exp_pos (-b), Real.exp_pos b]

/-- `|cot z + i| ≤ 2 e^{-2b} / |sin a|` for `z = a + ib`. -/
private lemma cot_add_I (a b : ℝ) (hc : 0 < |Real.sin a|) :
    ‖Complex.cos ((a : ℂ) + (b : ℂ) * I) / Complex.sin ((a : ℂ) + (b : ℂ) * I) + I‖ ≤
      2 * Real.exp (-b) / (|Real.sin a| * Real.exp b) := by
  set z : ℂ := (a : ℂ) + (b : ℂ) * I with hz
  have hsz : |Real.sin a| * Real.cosh b ≤ ‖Complex.sin z‖ := by
    have := Complex.abs_re_le_norm (Complex.sin z)
    rw [hz, re_sin, abs_mul, abs_of_pos (Real.cosh_pos b)] at this; exact this
  have hspos : 0 < ‖Complex.sin z‖ := lt_of_lt_of_le (mul_pos hc (Real.cosh_pos b)) hsz
  have hs0 : Complex.sin z ≠ 0 := norm_pos_iff.mp hspos
  have hid : Complex.cos z / Complex.sin z + I = Complex.exp (z * I) / Complex.sin z := by
    rw [Complex.exp_mul_I, eq_div_iff hs0, add_mul, div_mul_cancel₀ _ hs0]; ring
  rw [hid, norm_div, hz, norm_exp_mul_I, ← hz]
  rw [div_le_div_iff₀ hspos (by positivity)]
  have h1 := cosh_ge b
  have h2 : |Real.sin a| * (Real.exp b / 2) ≤ ‖Complex.sin z‖ :=
    le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hsz
  nlinarith [Real.exp_pos (-b), Real.exp_pos b]

/-- `c e^{-c t} ≤ 1/t` in the form used below. -/
private lemma exp_decay {c t : ℝ} (hc : 0 < c) (ht : 0 < t) : c * Real.exp (-(c * t)) ≤ 1 / t := by
  have h := Real.add_one_le_exp (c * t)
  have hp := Real.exp_pos (c * t)
  rw [Real.exp_neg, le_div_iff₀ ht]
  rw [show c * (Real.exp (c * t))⁻¹ * t = (c * t) / Real.exp (c * t) by ring, div_le_one hp]
  linarith

private theorem kphase (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (σ t : ℝ)
    (hx0 : 0 < σ + (m : ℝ)) (hx1 : σ + (m : ℝ) ≤ 3 / 2)
    (hcos : 1 / 16 ≤ Real.cos (Real.pi * σ / 2) ^ 2) (hsin : 1 / 4 ≤ Real.sin (Real.pi * σ) ^ 2)
    (ht : 1 ≤ t) :
    ‖(n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ)
        - (n : ℂ) * Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))
        + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
            (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) /
              Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2))
        - (r2 : ℂ) * (Real.pi : ℂ) *
            (Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) /
              Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
        + (n : ℂ) * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)‖ ≤ 12 * (n : ℝ) / t := by
  have ht0 : 0 < t := by linarith
  have hpi := Real.pi_pos
  have hw : (σ : ℂ) + (t : ℂ) * I + (m : ℂ) = ((σ + m : ℝ) : ℂ) + (t : ℂ) * I := by push_cast; ring
  have hz1 : (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2 =
      ((Real.pi * σ / 2 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have hz2 : (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
      ((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [hw, hz1, hz2]
  set A := Complex.digamma (((σ + m : ℝ) : ℂ) + (t : ℂ) * I) -
    (((Real.log t : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) with hA
  set B := Complex.sin (((Real.pi * σ / 2 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * I) /
    Complex.cos (((Real.pi * σ / 2 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * I) - I with hB
  set C := Complex.cos (((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I) /
    Complex.sin (((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I) + I with hC
  have hnC : (n : ℂ) = (r1 : ℂ) + 2 * (r2 : ℂ) := by exact_mod_cast hn.symm
  have hlog : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
    Real.log_div ht0.ne' (by positivity)
  rw [hlog]
  have hid : (n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ)
        - (n : ℂ) * Complex.digamma (((σ + m : ℝ) : ℂ) + (t : ℂ) * I)
        + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
            (Complex.sin (((Real.pi * σ / 2 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * I) /
              Complex.cos (((Real.pi * σ / 2 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * I))
        - (r2 : ℂ) * (Real.pi : ℂ) *
            (Complex.cos (((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I) /
              Complex.sin (((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I))
        + (n : ℂ) * ((Real.log t - Real.log (2 * Real.pi) : ℝ) : ℂ) =
      -((n : ℂ) * A) + (r1 : ℂ) * ((Real.pi : ℂ) / 2) * B - (r2 : ℂ) * (Real.pi : ℂ) * C := by
    rw [hA, hB, hC]; push_cast
    linear_combination (-((Real.pi : ℂ) / 2) * I) * hnC
  rw [hid]
  -- the three bounds
  have hAb : ‖A‖ ≤ 8 / t := digamma_phase hx0 hx1 ht
  have hc4 : 1 / 4 ≤ |Real.cos (Real.pi * σ / 2)| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact sq_le_sq.mp (by norm_num; linarith)
  have hs2 : 1 / 2 ≤ |Real.sin (Real.pi * σ)| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact sq_le_sq.mp (by norm_num; linarith)
  have hBb : ‖B‖ ≤ 8 * Real.exp (-(Real.pi * t)) := by
    refine (tan_sub_I _ _ (by linarith)).trans ?_
    have he : Real.exp (-(Real.pi * t)) = Real.exp (-(Real.pi * t / 2)) / Real.exp (Real.pi * t / 2) := by
      rw [← Real.exp_sub]; ring_nf
    rw [he, div_le_iff₀ (by positivity)]
    have hE := Real.exp_pos (Real.pi * t / 2)
    have hE' := Real.exp_pos (-(Real.pi * t / 2))
    field_simp
    nlinarith
  have hCb : ‖C‖ ≤ 4 * Real.exp (-(Real.pi * t)) := by
    refine (cot_add_I _ _ (by linarith)).trans ?_
    have h1 : Real.exp (-(Real.pi * t)) / (|Real.sin (Real.pi * σ)| * Real.exp (Real.pi * t)) ≤
        2 * Real.exp (-(Real.pi * t)) := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 1 ≤ Real.exp (Real.pi * t) := Real.one_le_exp (by positivity)
      have hE' := Real.exp_pos (-(Real.pi * t))
      have h4 : 1 / 2 * 1 ≤ |Real.sin (Real.pi * σ)| * Real.exp (Real.pi * t) :=
        mul_le_mul hs2 h3 (by norm_num) (abs_nonneg _)
      nlinarith
    calc 2 * Real.exp (-(Real.pi * t)) / (|Real.sin (Real.pi * σ)| * Real.exp (Real.pi * t))
        = 2 * (Real.exp (-(Real.pi * t)) / (|Real.sin (Real.pi * σ)| * Real.exp (Real.pi * t))) := by
          ring
      _ ≤ 2 * (2 * Real.exp (-(Real.pi * t))) := by gcongr
      _ = 4 * Real.exp (-(Real.pi * t)) := by ring
  have hdec := exp_decay hpi ht0
  have hr12 : (r1 : ℝ) + r2 ≤ n := by exact_mod_cast (show r1 + r2 ≤ n by omega)
  calc ‖-((n : ℂ) * A) + (r1 : ℂ) * ((Real.pi : ℂ) / 2) * B - (r2 : ℂ) * (Real.pi : ℂ) * C‖
      ≤ ‖(n : ℂ) * A‖ + ‖(r1 : ℂ) * ((Real.pi : ℂ) / 2) * B‖ + ‖(r2 : ℂ) * (Real.pi : ℂ) * C‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_neg])
    _ = (n : ℝ) * ‖A‖ + (r1 : ℝ) * (Real.pi / 2) * ‖B‖ + (r2 : ℝ) * Real.pi * ‖C‖ := by
        simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpi, norm_div, Complex.norm_ofNat]
    _ ≤ (n : ℝ) * (8 / t) + (r1 : ℝ) * (Real.pi / 2) * (8 * Real.exp (-(Real.pi * t))) +
          (r2 : ℝ) * Real.pi * (4 * Real.exp (-(Real.pi * t))) := by gcongr
    _ = (n : ℝ) * (8 / t) + 4 * (r1 + r2 : ℝ) * (Real.pi * Real.exp (-(Real.pi * t))) := by ring
    _ ≤ (n : ℝ) * (8 / t) + 4 * (r1 + r2 : ℝ) * (1 / t) := by gcongr
    _ ≤ 12 * (n : ℝ) / t := by
        have h1t : 0 < 1 / t := by positivity
        have : (n : ℝ) * (8 / t) + 4 * (r1 + r2 : ℝ) * (1 / t) = (8 * n + 4 * (r1 + r2)) * (1 / t) := by
          ring
        rw [this, show (12 : ℝ) * n / t = (12 * n) * (1 / t) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) h1t.le

end P246tKphase

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246t_kphase (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (σ t : ℝ)
    (hx0 : 0 < σ + (m : ℝ)) (hx1 : σ + (m : ℝ) ≤ 3 / 2)
    (hcos : 1 / 16 ≤ Real.cos (Real.pi * σ / 2) ^ 2) (hsin : 1 / 4 ≤ Real.sin (Real.pi * σ) ^ 2)
    (ht : 1 ≤ t) :
    ‖(n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ)
        - (n : ℂ) * Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))
        + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
            (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) /
              Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2))
        - (r2 : ℂ) * (Real.pi : ℂ) *
            (Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) /
              Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
        + (n : ℂ) * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)‖ ≤ 12 * (n : ℝ) / t :=
  P246tKphase.kphase n r1 r2 m hn σ t hx0 hx1 hcos hsin ht
