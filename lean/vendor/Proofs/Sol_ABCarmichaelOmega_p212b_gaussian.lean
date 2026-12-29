/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212b_gaussian`, Prove2Me theorem 02b96d0e-aa2b-5d2c-bd3b-9e0148f28ca9
  https://prove2.me/theorems/02b96d0e-aa2b-5d2c-bd3b-9e0148f28ca9
Submission 3364005e-9ea9-4636-89d3-35f02fd2d9b1 by vincentmele,
  submitted 2026-12-25 00:50 UTC, accepted 2026-12-25 00:51 UTC.
Statement by vincentmele, published 2026-12-25 00:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:51 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212b_gaussian`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichaelOmega

namespace P212bGaussian

open ABCarmichaelOmega

private lemma phase_cont : Continuous phase := by
  unfold phase
  fun_prop

private lemma phase_eq (θ : ℝ) :
    phase θ = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
  unfold phase
  congr 1
  push_cast
  ring

private lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_one : phase 1 = 1 := by
  unfold phase
  have : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this]
  exact Complex.exp_two_pi_mul_I

private lemma phase_periodic : Function.Periodic phase 1 := by
  intro x
  rw [phase_add, phase_one, mul_one]

/-- `|1 - ρ + ρ e(θ)|² = 1 - 4ρ(1-ρ) sin²(πθ)`. -/
private lemma norm_sq_eq (ρ θ : ℝ) :
    ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ 2 = 1 - 4 * ρ * (1 - ρ) * Real.sin (Real.pi * θ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, phase_eq]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, Complex.add_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im]
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  have h2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
    have : 2 * Real.pi * θ = 2 * (Real.pi * θ) := by ring
    rw [this, Real.cos_two_mul, Real.cos_sq']
    ring
  linear_combination ρ ^ 2 * h1 + 2 * ρ * (1 - ρ) * h2

/-- Jordan's inequality in the form `4θ² ≤ sin²(πθ)` for `|θ| ≤ 1/2`. -/
private lemma jordan_sq (θ : ℝ) (h : |θ| ≤ 1 / 2) : 4 * θ ^ 2 ≤ Real.sin (Real.pi * θ) ^ 2 := by
  have hpi := Real.pi_pos
  have hs : 2 * |θ| ≤ Real.sin (Real.pi * |θ|) := by
    have := Real.mul_le_sin (x := Real.pi * |θ|) (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left h hpi.le])
    have e : 2 / Real.pi * (Real.pi * |θ|) = 2 * |θ| := by field_simp
    linarith
  have hsq : Real.sin (Real.pi * θ) ^ 2 = Real.sin (Real.pi * |θ|) ^ 2 := by
    rcases abs_cases θ with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.sin_neg, neg_sq]
  rw [hsq]
  have : 4 * θ ^ 2 = (2 * |θ|) ^ 2 := by rw [mul_pow, sq_abs]; ring
  rw [this]
  exact pow_le_pow_left₀ (by positivity) hs 2

/-- The pointwise Gaussian bound on `[-1/2, 1/2]`. -/
private lemma pt_bound (N : ℕ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (θ : ℝ) (h : |θ| ≤ 1 / 2) :
    ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N ≤
      Real.exp (-(8 * ρ * (1 - ρ) * N) * θ ^ 2) := by
  have hc : 0 ≤ ρ * (1 - ρ) := mul_nonneg hρ0.le (by linarith)
  set f : ℝ := ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ with hf
  have hf0 : 0 ≤ f := norm_nonneg _
  have hj := jordan_sq θ h
  have hf2 : f ^ 2 ≤ Real.exp (-(16 * ρ * (1 - ρ) * θ ^ 2)) := by
    have e := norm_sq_eq ρ θ
    have hexp := Real.add_one_le_exp (-(16 * ρ * (1 - ρ) * θ ^ 2))
    rw [← hf] at e
    nlinarith [mul_le_mul_of_nonneg_left hj (mul_nonneg hc (by norm_num : (0:ℝ) ≤ 4))]
  have hesq : Real.exp (-(8 * ρ * (1 - ρ) * θ ^ 2)) ^ 2 =
      Real.exp (-(16 * ρ * (1 - ρ) * θ ^ 2)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hf1 : f ≤ Real.exp (-(8 * ρ * (1 - ρ) * θ ^ 2)) := by
    refine (sq_le_sq₀ hf0 (Real.exp_pos _).le).1 ?_
    rw [hesq]
    exact hf2
  calc f ^ N ≤ Real.exp (-(8 * ρ * (1 - ρ) * θ ^ 2)) ^ N := pow_le_pow_left₀ hf0 hf1 N
    _ = Real.exp (-(8 * ρ * (1 - ρ) * N) * θ ^ 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

private theorem solution (N : ℕ) (hN : 1 ≤ N) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N) ≤
      Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * N)) := by
  set F : ℝ → ℝ := fun θ => ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N with hF
  have hFc : Continuous F := by
    have := phase_cont
    simp only [hF]
    fun_prop
  have hFp : Function.Periodic F 1 := by
    intro x
    simp only [hF]
    rw [phase_periodic x]
  have hb : 0 < 8 * ρ * (1 - ρ) * (N : ℝ) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : 0 < 1 - ρ := by linarith
    exact mul_pos (mul_pos (mul_pos (by norm_num) hρ0) h1) hNpos
  set G : ℝ → ℝ := fun θ => Real.exp (-(8 * ρ * (1 - ρ) * N) * θ ^ 2) with hG
  have hGc : Continuous G := by simp only [hG]; fun_prop
  have hper : ∫ θ in (0 : ℝ)..1, F θ = ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), F θ := by
    have h := hFp.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
    rw [zero_add] at h
    rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num] at h
    exact h.symm
  have hmono : ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), F θ ≤ ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), G θ := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hFc.intervalIntegrable _ _)
      (hGc.intervalIntegrable _ _) (fun θ hθ => ?_)
    exact pt_bound N ρ hρ0 hρ1 θ (abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩)
  have hint : ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), G θ ≤ ∫ θ : ℝ, G θ := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
      (Filter.Eventually.of_forall fun θ => (Real.exp_pos _).le)
  have hgauss : ∫ θ : ℝ, G θ = Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * N)) :=
    integral_gaussian _
  calc (∫ θ in (0 : ℝ)..1, F θ) = ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), F θ := hper
    _ ≤ ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), G θ := hmono
    _ ≤ ∫ θ : ℝ, G θ := hint
    _ = _ := hgauss

end P212bGaussian

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212b_gaussian (N : ℕ) (hN : 1 ≤ N) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * ABCarmichaelOmega.phase θ‖ ^ N) ≤
      Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * N)) :=
  P212bGaussian.solution N hN ρ hρ0 hρ1
