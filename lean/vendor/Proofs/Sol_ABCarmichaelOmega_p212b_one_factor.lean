/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212b_one_factor`, Prove2Me theorem 664a14d6-2069-5758-bfd1-1cdc0777db03
  https://prove2.me/theorems/664a14d6-2069-5758-bfd1-1cdc0777db03
Submission a09113a5-fab7-4c89-afcf-e7dc5fdd2b73 by vincentmele,
  submitted 2026-12-25 00:50 UTC, accepted 2026-12-25 00:50 UTC.
Statement by vincentmele, published 2026-12-25 00:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:50 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212b_one_factor`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichaelOmega

namespace P212bOneFactor

open ABCarmichaelOmega

private lemma phase_cont : Continuous phase := by
  unfold phase
  fun_prop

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

private lemma phase_half : phase (1 / 2) = -1 := by
  unfold phase
  have : 2 * (Real.pi : ℂ) * Complex.I * (((1 : ℝ) / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this]
  exact Complex.exp_pi_mul_I

private lemma phase_periodic : Function.Periodic phase 1 := by
  intro x
  rw [phase_add, phase_one, mul_one]

/-- The integral of a 1-periodic function over `[0,1]` is unchanged by a shift of the argument. -/
private lemma shift_integral {F : ℝ → ℝ} (hF : Function.Periodic F 1) (c : ℝ) :
    ∫ θ in (0 : ℝ)..1, F (θ + c) = ∫ θ in (0 : ℝ)..1, F θ := by
  rw [intervalIntegral.integral_comp_add_right]
  have h := hF.intervalIntegral_add_eq c 0
  rw [zero_add] at h ⊢
  rw [add_comm 1 c]
  exact h

private lemma cont_G (ρ : ℝ) (z : ℂ) (N : ℕ) :
    Continuous fun θ : ℝ => ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z * phase θ‖ ^ N := by
  have := phase_cont
  fun_prop

private theorem solution (N : ℕ) (ρ : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z * phase θ‖ ^ N) ≤
      ∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N := by
  set F : ℝ → ℝ := fun θ => ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N with hF
  have hFc : Continuous F := by
    have := cont_G ρ 1 N
    simpa [hF] using this
  have hFp : Function.Periodic F 1 := by
    intro x
    simp only [hF]
    rw [phase_periodic x]
  set r : ℝ := ‖z‖ with hr
  set φ : ℝ := Complex.arg z / (2 * Real.pi) with hφ
  have hr0 : 0 ≤ r := norm_nonneg z
  have hphφ : phase φ = Complex.exp (Complex.arg z * Complex.I) := by
    unfold phase
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [hφ]
    push_cast
    field_simp
  have hzφ : z = (r : ℂ) * phase φ := by
    rw [hphφ]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  set μ : ℝ := (1 + r) / 2 with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : 0 ≤ 1 - μ := by rw [hμ]; linarith
  have key : ∀ θ : ℝ, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z * phase θ‖ ^ N ≤
      μ * F (θ + φ) + (1 - μ) * F (θ + (φ + 1 / 2)) := by
    intro θ
    have hdec : (1 - (ρ : ℂ)) + (ρ : ℂ) * z * phase θ =
        (μ : ℂ) * ((1 - (ρ : ℂ)) + (ρ : ℂ) * phase (θ + φ)) +
          ((1 - μ : ℝ) : ℂ) * ((1 - (ρ : ℂ)) + (ρ : ℂ) * phase (θ + (φ + 1 / 2))) := by
      rw [phase_add θ (φ + 1 / 2), phase_add θ φ, phase_add φ (1 / 2), phase_half]
      conv_lhs => rw [hzφ]
      simp only [hμ]
      push_cast
      ring
    have h1 : ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z * phase θ‖ ≤
        μ * ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase (θ + φ)‖ +
          (1 - μ) * ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase (θ + (φ + 1 / 2))‖ := by
      rw [hdec]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hμ0,
        Real.norm_of_nonneg hμ1]
    have h2 := (convexOn_pow (𝕜 := ℝ) N).2 (Set.mem_Ici.mpr (norm_nonneg
      ((1 - (ρ : ℂ)) + (ρ : ℂ) * phase (θ + φ)))) (Set.mem_Ici.mpr (norm_nonneg
      ((1 - (ρ : ℂ)) + (ρ : ℂ) * phase (θ + (φ + 1 / 2))))) hμ0 hμ1 (by ring)
    simp only [smul_eq_mul] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 N).trans h2
  have hi1 : IntervalIntegrable (fun θ : ℝ => ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z * phase θ‖ ^ N)
      MeasureTheory.volume 0 1 := (cont_G ρ z N).intervalIntegrable _ _
  have hs1 : IntervalIntegrable (fun θ : ℝ => μ * F (θ + φ)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hFc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
  have hs2 : IntervalIntegrable (fun θ : ℝ => (1 - μ) * F (θ + (φ + 1 / 2)))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hFc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
  calc (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z * phase θ‖ ^ N)
      ≤ ∫ θ in (0 : ℝ)..1, (μ * F (θ + φ) + (1 - μ) * F (θ + (φ + 1 / 2))) :=
        intervalIntegral.integral_mono_on zero_le_one hi1 (hs1.add hs2) (fun θ _ => key θ)
    _ = μ * (∫ θ in (0 : ℝ)..1, F θ) + (1 - μ) * (∫ θ in (0 : ℝ)..1, F θ) := by
        rw [intervalIntegral.integral_add hs1 hs2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, shift_integral hFp, shift_integral hFp]
    _ = ∫ θ in (0 : ℝ)..1, F θ := by ring

end P212bOneFactor

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212b_one_factor (N : ℕ) (ρ : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z * ABCarmichaelOmega.phase θ‖ ^ N) ≤
      ∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * ABCarmichaelOmega.phase θ‖ ^ N :=
  P212bOneFactor.solution N ρ z hz
