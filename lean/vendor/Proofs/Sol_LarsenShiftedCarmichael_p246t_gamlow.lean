/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246t_gamlow`, Prove2Me theorem ade22803-5e3a-5200-b5c1-e7c3f76f9cfa
  https://prove2.me/theorems/ade22803-5e3a-5200-b5c1-e7c3f76f9cfa
Submission b4380705-26f2-4499-9456-334119f9240a by vincentmele,
  submitted 2026-12-30 10:31 UTC, accepted 2026-12-30 10:32 UTC.
Statement by vincentmele, published 2026-12-30 10:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 10:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246t_gamlow`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_Zeta23_StirlingVert_digamma_stirling

/-!
# Explicit lower bounds for `|Γ(x + iy)|`

* Away from the real axis (`1 ≤ x ≤ 3/2`, `|y| ≥ 1/2`): the anchor `|Γ(3/2 + iy)|² = π(1/4 + y²)/cosh(πy)`
  (reflection formula) and the mean value theorem for `u ↦ log |Γ(u + iy)|²`, whose derivative is
  `2 Re ψ(u + iy) ≤ log(9/4 + y²) + 6/y²` by the explicit Stirling bound for the digamma function.
* Near the real axis (`5/4 ≤ x ≤ 3/2`, `|y| ≤ 1/2`): `Γ(z) Γ(2 - z) = (1 - z) π / sin(πz)`, with
  `|Γ(2 - z)| ≤ Γ(2 - x) ≤ 2` and `|sin(πz)| ≤ cosh(πy) < 5`.
-/

open Complex

namespace P246tGamlow

private lemma normSq_Gamma_half (y : ℝ) :
    ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I with hz
  have hconj : (starRingEnd ℂ) z = 1 - z := by
    apply Complex.ext <;> simp [hz]; norm_num
  have h1 := Complex.Gamma_mul_Gamma_one_sub z
  rw [← hconj, Complex.Gamma_conj, Complex.mul_conj] at h1
  have hsin : Complex.sin (↑Real.pi * z) = ((Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
    have : (↑Real.pi : ℂ) * z = ((Real.pi * y : ℝ) : ℂ) * I + ↑Real.pi / 2 := by
      rw [hz]; push_cast; ring
    rw [this, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hsin] at h1
  rw [← Complex.normSq_eq_norm_sq]
  exact_mod_cast h1

private lemma normSq_Gamma_three_half (y : ℝ) :
    ‖Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      Real.pi * (1 / 4 + y ^ 2) / Real.cosh (Real.pi * y) := by
  have hne : ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h := Complex.Gamma_add_one _ hne
  have he : ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I + 1 = ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
    push_cast; ring
  rw [he] at h
  rw [h, norm_mul, mul_pow, normSq_Gamma_half]
  have : ‖((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ ^ 2 = 1 / 4 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; norm_num
  rw [this]; ring

private lemma re_digamma_le {u y : ℝ} (hu : 0 < u) (hu2 : u ≤ 3 / 2) (hy : 1 / 2 ≤ |y|) :
    (Complex.digamma ((u : ℂ) + (y : ℂ) * I)).re ≤ Real.log (9 / 4 + y ^ 2) / 2 + 3 / y ^ 2 := by
  set w : ℂ := (u : ℂ) + (y : ℂ) * I with hw
  have hwre : w.re = u := by simp [hw]
  have hwim : w.im = y := by simp [hw]
  have hS := Zeta23.StirlingVert.digamma_stirling (w := w) (by rw [hwre]; exact hu)
    (by rw [hwim]; exact hy)
  rw [hwim] at hS
  have h1 : (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re ≤ 3 / y ^ 2 :=
    (Complex.re_le_norm _).trans hS
  have hnorm : ‖w‖ ^ 2 = u ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hw, Complex.normSq_add_mul_I]
  have hns : 0 < Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq, hnorm]; positivity
  have h2 : 0 ≤ ((1 / 2 : ℂ) / w).re := by
    rw [Complex.div_re, hwre]
    have h12 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have h12' : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h12, h12']
    have : 0 ≤ 1 / 2 * u / Complex.normSq w := by positivity
    simpa using this
  have h3 : (Complex.log w).re ≤ Real.log (9 / 4 + y ^ 2) / 2 := by
    rw [Complex.log_re]
    have : Real.log (‖w‖ ^ 2) ≤ Real.log (9 / 4 + y ^ 2) := by
      apply Real.log_le_log (by rw [hnorm]; positivity)
      rw [hnorm]; nlinarith
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hsplit : (Complex.digamma w).re = (Complex.log w).re - ((1 / 2 : ℂ) / w).re +
      (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re := by
    simp only [Complex.add_re, Complex.sub_re]; ring
  linarith

private lemma hasDerivAt_normSq_Gamma (y u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => ‖Complex.Gamma ((v : ℂ) + (y : ℂ) * I)‖ ^ 2)
      (2 * (‖Complex.Gamma ((u : ℂ) + (y : ℂ) * I)‖ ^ 2 *
        (Complex.digamma ((u : ℂ) + (y : ℂ) * I)).re)) u := by
  set w : ℂ := (u : ℂ) + (y : ℂ) * I with hw
  have hwre : 0 < w.re := by simp [hw, hu]
  have hne : ∀ m : ℕ, w ≠ -m := by
    intro m h; have := congrArg Complex.re h
    simp [hw] at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hG : HasDerivAt Complex.Gamma (deriv Complex.Gamma w) w :=
    (Complex.differentiableAt_Gamma w hne).hasDerivAt
  have hG2 : HasDerivAt (fun z : ℂ => Complex.Gamma (z + (y : ℂ) * I)) (deriv Complex.Gamma w) (u : ℂ) :=
    HasDerivAt.comp_add_const (u : ℂ) ((y : ℂ) * I) hG
  have hG3 := (hG2.comp_ofReal).norm_sq
  convert hG3 using 1
  have hΓ : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hwre
  have hd : deriv Complex.Gamma w = Complex.Gamma w * Complex.digamma w := by
    rw [Complex.digamma_def, logDeriv_apply]; field_simp
  rw [Complex.inner, hd]
  have : Complex.Gamma w * Complex.digamma w * (starRingEnd ℂ) (Complex.Gamma w) =
      ((‖Complex.Gamma w‖ ^ 2 : ℝ) : ℂ) * Complex.digamma w := by
    rw [mul_comm (Complex.Gamma w), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]

private theorem gamma_low_far (x y : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 3 / 2) (hy : 1 / 2 ≤ |y|) :
    Real.pi * (1 / 4 + y ^ 2) / Real.cosh (Real.pi * y) ≤
      ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * (9 / 4 + y ^ 2) ^ (3 / 2 - x) *
        Real.exp (6 * (3 / 2 - x) / y ^ 2) := by
  set M := Real.log (9 / 4 + y ^ 2) / 2 + 3 / y ^ 2 with hM
  set N : ℝ → ℝ := fun v => ‖Complex.Gamma ((v : ℂ) + (y : ℂ) * I)‖ ^ 2 with hN
  have hNpos : ∀ v : ℝ, 0 < v → 0 < N v := by
    intro v hv
    have : Complex.Gamma ((v : ℂ) + (y : ℂ) * I) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [hv])
    simp only [hN]; positivity
  set h : ℝ → ℝ := fun v => Real.log (N v) - 2 * M * v with hh
  have hderiv : ∀ v : ℝ, 0 < v →
      HasDerivAt h (2 * (Complex.digamma ((v : ℂ) + (y : ℂ) * I)).re - 2 * M) v := by
    intro v hv
    have hN' : ‖Complex.Gamma ((v : ℂ) + (y : ℂ) * I)‖ ^ 2 ≠ 0 := (hNpos v hv).ne'
    have h1 := (hasDerivAt_normSq_Gamma y v hv).log hN'
    have h2 := (h1.sub ((hasDerivAt_id v).const_mul (2 * M))).congr_deriv
      (show _ = 2 * (Complex.digamma ((v : ℂ) + (y : ℂ) * I)).re - 2 * M from by
        have hN0 : ‖Complex.Gamma ((v : ℂ) + (y : ℂ) * I)‖ ≠ 0 := fun h0 => hN' (by rw [h0]; ring)
        field_simp)
    exact h2
  have hanti : AntitoneOn h (Set.Icc x (3 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro v hv
      exact (hderiv v (by linarith [hv.1])).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      exact (hderiv v (by linarith [hv.1])).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(hderiv v (by linarith [hv.1])).deriv]
      have := re_digamma_le (u := v) (y := y) (by linarith [hv.1]) (by linarith [hv.2]) hy
      linarith
  have hle : h (3 / 2) ≤ h x := hanti ⟨le_rfl, hx2⟩ ⟨hx2, le_rfl⟩ hx2
  simp only [hh] at hle
  have hx0 : 0 < x := by linarith
  have hlog : Real.log (N (3 / 2)) ≤ Real.log (N x) + 2 * M * (3 / 2 - x) := by linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log (hNpos _ (by norm_num)), Real.exp_log (hNpos x hx0)] at hexp
  have hA : N (3 / 2) = Real.pi * (1 / 4 + y ^ 2) / Real.cosh (Real.pi * y) := by
    simp only [hN]; exact_mod_cast normSq_Gamma_three_half y
  have hB : Real.exp (2 * M * (3 / 2 - x)) =
      (9 / 4 + y ^ 2) ^ (3 / 2 - x) * Real.exp (6 * (3 / 2 - x) / y ^ 2) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, hM]
    congr 1; ring
  rw [hA, hB] at hexp
  calc Real.pi * (1 / 4 + y ^ 2) / Real.cosh (Real.pi * y)
      ≤ N x * ((9 / 4 + y ^ 2) ^ (3 / 2 - x) * Real.exp (6 * (3 / 2 - x) / y ^ 2)) := hexp
    _ = _ := by simp only [hN]; ring

private lemma norm_Gamma_le_Gamma_re {w : ℂ} (hw : 0 < w.re) : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Complex.GammaIntegral, Real.Gamma_eq_integral hw]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

private lemma Gamma_le_two {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) : Real.Gamma a ≤ 2 := by
  have h1 : Real.Gamma (a + 1) ≤ 1 := by
    have := Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1) (y := 2) (z := a + 1)
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      ⟨by linarith, by linarith⟩
    rw [Real.Gamma_one, Real.Gamma_two, max_self] at this; exact this
  have h2 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one (by linarith)
  have hpos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos (by linarith)
  nlinarith

private lemma normSq_sin (a b : ℝ) :
    ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  have : Complex.sin ((a : ℂ) + (b : ℂ) * I) =
      ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * I := by
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linear_combination (Real.sin a) ^ 2 * Real.cosh_sq b + (Real.sinh b) ^ 2 * Real.sin_sq_add_cos_sq a

private lemma cosh_half_pi_lt : Real.cosh (Real.pi / 2) < 5 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (Real.pi / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [Real.pi_lt_four])
  have h2 : Real.exp 2 < 7.4 := by
    have := Real.exp_one_lt_d9
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h3]; nlinarith [Real.exp_pos 1]
  have h4 : Real.exp (-(Real.pi / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [Real.pi_pos]
  linarith

private theorem gamma_low_near (x y : ℝ) (hx1 : 5 / 4 ≤ x) (hx2 : x ≤ 3 / 2) (hy : |y| ≤ 1 / 2) :
    1 / 400 ≤ ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I with hz
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have h1z : (1 : ℂ) - z ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this; linarith
  have hrec := Complex.Gamma_add_one (1 - z) h1z
  have hw : (1 - z + 1) = ((2 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by rw [hz]; push_cast; ring
  rw [hw] at hrec
  have hprod : Complex.Gamma z * Complex.Gamma (((2 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
      (1 - z) * (↑Real.pi / Complex.sin (↑Real.pi * z)) := by
    rw [hrec, ← hrefl]; ring
  have hnorm := congrArg (‖·‖) hprod
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos] at hnorm
  -- bounds
  have hz0 : 0 < z.re := by simp [hz]; linarith
  have hΓz : 0 < ‖Complex.Gamma z‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz0)
  have hre2 : 0 < (((2 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I).re := by simp; linarith
  have hΓ2pos : 0 < ‖Complex.Gamma (((2 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hre2)
  have hΓ2 : ‖Complex.Gamma (((2 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)‖ ≤ 2 := by
    refine (norm_Gamma_le_Gamma_re hre2).trans ?_
    have : (((2 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I).re = 2 - x := by simp
    rw [this]; exact Gamma_le_two (by linarith) (by linarith)
  have h1zn : 1 / 4 ≤ ‖(1 : ℂ) - z‖ := by
    have := Complex.abs_re_le_norm ((1 : ℂ) - z)
    have hre : ((1 : ℂ) - z).re = 1 - x := by simp [hz]
    rw [hre, abs_of_neg (by linarith)] at this; linarith
  have hsinz : ‖Complex.sin (↑Real.pi * z)‖ < 5 := by
    have he : (↑Real.pi : ℂ) * z = ((Real.pi * x : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * I := by
      rw [hz]; push_cast; ring
    have hsq := normSq_sin (Real.pi * x) (Real.pi * y)
    rw [← he] at hsq
    have hc : Real.cosh (Real.pi * y) ≤ Real.cosh (Real.pi / 2) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos (show (0 : ℝ) < Real.pi / 2 by positivity)]
      nlinarith [Real.pi_pos]
    have hs1 := Real.sin_sq_le_one (Real.pi * x)
    have hch := Real.cosh_sq (Real.pi * y)
    have hlt := cosh_half_pi_lt
    have hcpos : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
    nlinarith [norm_nonneg (Complex.sin (↑Real.pi * z))]
  have hsinpos : 0 < ‖Complex.sin (↑Real.pi * z)‖ := by
    rcases (norm_nonneg (Complex.sin (↑Real.pi * z))).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero, mul_zero] at hnorm
      exact absurd hnorm (mul_pos hΓz hΓ2pos).ne'
  have hpi := Real.pi_gt_three
  have key : 3 / 40 ≤ ‖Complex.Gamma z‖ := by
    have h5 : ‖(1 : ℂ) - z‖ * (Real.pi / ‖Complex.sin (↑Real.pi * z)‖) ≥ 1 / 4 * (3 / 5) := by
      have : Real.pi / ‖Complex.sin (↑Real.pi * z)‖ ≥ 3 / 5 := by
        rw [ge_iff_le, le_div_iff₀ hsinpos]; nlinarith
      have h0 : 0 ≤ Real.pi / ‖Complex.sin (↑Real.pi * z)‖ := by positivity
      nlinarith
    rw [← hnorm] at h5
    nlinarith
  nlinarith

end P246tGamlow

open Complex in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246t_gamlow :
    (∀ x y : ℝ, 1 ≤ x → x ≤ 3 / 2 → 1 / 2 ≤ |y| →
      Real.pi * (1 / 4 + y ^ 2) / Real.cosh (Real.pi * y) ≤
        ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 * (9 / 4 + y ^ 2) ^ (3 / 2 - x) *
          Real.exp (6 * (3 / 2 - x) / y ^ 2)) ∧
    (∀ x y : ℝ, 5 / 4 ≤ x → x ≤ 3 / 2 → |y| ≤ 1 / 2 →
      1 / 400 ≤ ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) :=
  ⟨P246tGamlow.gamma_low_far, P246tGamlow.gamma_low_near⟩
