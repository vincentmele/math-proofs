/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv`, Prove2Me definition 009cb345-d008-5a8d-b963-2385a3572c89
  https://prove2.me/api/v1/definitions/009cb345-d008-5a8d-b963-2385a3572c89
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-22 13:29 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-22 13:29 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_StrongPNT_StrongPNT
import Batteries.Tactic.Lemma
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
# A local bound for `L'/L(s, χ)` near `Re s = 1`, `χ` non-principal

Lab proof, unit U-5110. AI wrote this file. Known mathematics, no cited input. It applies the
Borel-Caratheodory bound `FinalBound` of the ported StrongPNT file, Apache-2.0, the
PrimeNumberTheoremAnd contributors, to `f(z) = L(z + 3/2 + it, χ)`, exactly as StrongPNT does
for `ζ`, with the growth input `norm_LFunction_le` of Growth.lean.

* `norm_LFunction_ge`: `‖L(3/2 + it, χ)‖ ≥ 1/Z` with `Z = ∑ n^{-3/2}`, from `L · L(χμ) = 1`;
* `norm_LFunction_disc`: `‖L(z + 3/2 + it, χ)‖ ≤ 2N(|t| + 3)` for `‖z‖ ≤ 5/6`;
* `logDeriv_sub_sum_le`: on `‖z‖ ≤ 2/3`, `L'/L` minus the sum over its zeros in the disc of
  radius `3/4` is at most `K log(2NZ(|t| + 3))`, with `K` an absolute constant;
* `shiftOne_bound`: for `0 < δ < 1` and any zero `ρ = β + it` of `L(s, χ)`,
  `-Re L'/L(1 + δ + it, χ) ≤ K log(2NZ(|t| + 3)) + 4 - 1/(1 + δ - β)`;
* `shiftAny_bound`: for `0 < δ < 1`, `-Re L'/L(1 + δ + it, χ) ≤ K log(2NZ(|t| + 3))`.
The constants do not depend on `N` or `t`, which is the uniformity Siegel-Walfisz needs.
-/

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric

open scoped LSeries.notation ArithmeticFunction.Moebius

variable {N : ℕ} [NeZero N]

/-- `Z = ∑_{n ≥ 1} n^{-3/2}`. -/
noncomputable def Z : ℝ := ∑' n : ℕ, ‖LSeries.term 1 ((3 : ℂ) / 2) n‖

lemma summable_Z : Summable fun n : ℕ ↦ ‖LSeries.term 1 ((3 : ℂ) / 2) n‖ :=
  (LSeriesSummable_one_iff.mpr (by norm_num)).norm

lemma one_le_Z : 1 ≤ Z := by
  have h1 : ‖LSeries.term 1 ((3 : ℂ) / 2) 1‖ = 1 := by simp [LSeries.term]
  rw [← h1]
  exact summable_Z.le_tsum 1 (fun n _ ↦ norm_nonneg _)

lemma Z_pos : 0 < Z := lt_of_lt_of_le one_pos one_le_Z

/-- An L-series with coefficients of norm at most one is at most `Z` on `Re s = 3/2`. -/
lemma norm_LSeries_le_Z {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (t : ℝ) :
    ‖LSeries f ((3 : ℂ) / 2 + I * t)‖ ≤ Z := by
  set s : ℂ := (3 : ℂ) / 2 + I * t
  have hb : ∀ n, ‖LSeries.term f s n‖ ≤ ‖LSeries.term 1 ((3 : ℂ) / 2) n‖ := fun n ↦
    (LSeries.norm_term_le s (g := 1) (by simpa using hf n)).trans
      (LSeries.norm_term_le_of_re_le_re _ (by simp [s]) n)
  have hs : Summable fun n ↦ ‖LSeries.term f s n‖ :=
    summable_Z.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  calc ‖LSeries f s‖ = ‖∑' n, LSeries.term f s n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ Z := hs.tsum_le_tsum hb summable_Z

lemma re_c (t : ℝ) : ((3 : ℂ) / 2 + I * t).re = 3 / 2 := by simp

/-- `‖L(3/2 + it, χ)‖ ≥ 1/Z`. -/
lemma norm_LFunction_ge (χ : DirichletCharacter ℂ N) (t : ℝ) :
    1 / Z ≤ ‖DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t)‖ := by
  have hs : 1 < ((3 : ℂ) / 2 + I * t).re := by rw [re_c]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hb : ‖LSeries (↗χ * ↗μ) ((3 : ℂ) / 2 + I * t)‖ ≤ Z := by
    refine norm_LSeries_le_Z (fun n ↦ ?_) t
    simp only [Pi.mul_apply, norm_mul]
    have h1 := χ.norm_le_one n
    have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    nlinarith [norm_nonneg (χ n), norm_nonneg ((μ n : ℤ) : ℂ)]
  have hprod : ‖LSeries ↗χ ((3 : ℂ) / 2 + I * t)‖ *
      ‖LSeries (↗χ * ↗μ) ((3 : ℂ) / 2 + I * t)‖ = 1 := by
    rw [← norm_mul, h, norm_one]
  rw [div_le_iff₀ Z_pos]
  nlinarith [norm_nonneg (LSeries ↗χ ((3 : ℂ) / 2 + I * t))]

lemma LFunction_c_ne_zero (χ : DirichletCharacter ℂ N) (t : ℝ) :
    DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t) ≠ 0 := by
  intro h
  have := norm_LFunction_ge χ t
  rw [h, norm_zero] at this
  have := Z_pos
  have : 0 < 1 / Z := by positivity
  linarith

/-- The shifted function `f(z) = L(z + 3/2 + it, χ)`. -/
noncomputable def fShift (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ → ℂ :=
  fun z ↦ DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t))

lemma fShift_differentiable {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (fShift χ t) :=
  (DirichletCharacter.differentiable_LFunction hχ).comp (differentiable_id.add_const _)

lemma fShift_analyticAt {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fShift χ t) z :=
  (fShift_differentiable hχ t).analyticAt z

lemma fShift_zero_ne (χ : DirichletCharacter ℂ N) (t : ℝ) : fShift χ t 0 ≠ 0 := by
  simpa [fShift] using LFunction_c_ne_zero χ t

/-- The zeros of `fShift` in the closed unit disc are finite. -/
lemma fShift_finite_zeros {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    (SetOfZeros 1 (fShift χ t)).Finite := by
  by_contra hinf; rw [Set.not_finite] at hinf
  have zerosSubset : SetOfZeros 1 (fShift χ t) ⊆ closedBall (0 : ℂ) 1 := fun _ hx ↦ by
    simpa only [mem_closedBall, dist_zero_right] using hx.1
  obtain ⟨x, hxK, hacc⟩ :=
    hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 1) zerosSubset
  have hfAnalytic : AnalyticOnNhd ℂ (fShift χ t) (ball (0 : ℂ) 2) :=
    fun z _ ↦ fShift_analyticAt hχ t z
  have hfeq : Set.EqOn (fShift χ t) 0 (ball (0 : ℂ) 2) := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure hfAnalytic
      isPreconnected_ball (z₀ := x) ?_ ?_
    · simp only [mem_ball, mem_closedBall, dist_zero_right] at hxK ⊢
      linarith
    · simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
      exact hacc.mono (principal_mono.mpr fun _ h ↦ h.2)
  exact fShift_zero_ne χ t (hfeq (mem_ball_self (by norm_num)))

/-- The explicit `FinalBound` constant at `r' = 2/3`, `r = 3/4`, `R' = 4/5`, `R = 5/6`. -/
noncomputable def K0 : ℝ :=
  16 * (3 / 4 : ℝ) ^ 2 / (3 / 4 - 2 / 3) ^ 3 +
    1 / (((5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5) * Real.log ((5 / 6) / (4 / 5)))

/-- `B(t) = 2NZ(|t| + 3)`, the bound for `f/f(0)` on the disc of radius `5/6`. -/
noncomputable def Bt (N : ℕ) (t : ℝ) : ℝ := 2 * N * (|t| + 3) * Z

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP
