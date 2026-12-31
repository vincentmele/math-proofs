/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.LFunction_eq_integral`, Prove2Me theorem fa0a13a6-0765-5151-aa0f-e7054264ceff
  https://prove2.me/theorems/fa0a13a6-0765-5151-aa0f-e7054264ceff
Submission 124522c8-1432-46d8-bb97-711599046c18 by vincentmele,
  submitted 2026-12-22 13:29 UTC, accepted 2026-12-22 13:30 UTC.
Statement by vincentmele, published 2026-12-22 13:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LFunction_eq_integral`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_integral_eq_mellin
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_Icc_le
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_Growth.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Finset Filter Asymptotics MeasureTheory Set

open scoped LSeries.notation

variable {N : ℕ}

private lemma norm_A_le [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    ‖A χ t‖ ≤ N := norm_sum_Icc_le hχ _

private lemma measurable_A (χ : DirichletCharacter ℂ N) : Measurable (A χ) :=
  (measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k)).comp Nat.measurable_floor

private lemma differentiableAt_mellin_g [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ (mellin (g χ)) (-s) := by
  have hmeas : Measurable (g χ) := (measurable_A χ).indicator measurableSet_Ioi
  have hbdd : ∀ t, ‖g χ t‖ ≤ N := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem ht]; exact norm_A_le hχ t
    · simp [g, indicator_of_notMem ht]
  refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    refine ⟨Ioi 0 ∩ Iio (x + 1), inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith)), ?_⟩
    refine Measure.integrableOn_of_bounded (M := N) ?_ hmeas.aestronglyMeasurable
      (Eventually.of_forall hbdd)
    rw [Ioi_inter_Iio, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  · refine IsBigO.of_bound N (Eventually.of_forall fun t ↦ ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]; exact hbdd t
  · simpa using hs
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have : t ∉ Ioi (1 : ℝ) := fun h ↦ by
      rw [Set.mem_Ioi] at h; linarith [ht.2]
    simp only [g, indicator_of_notMem this]
  · simp

/-- Partial summation on `Re s > 1`. -/
private lemma LSeries_eq_integral [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries ↗χ s = s * ∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1)) := by
  have hS : LSeriesSummable ↗χ s :=
    (DirichletCharacter.LSeriesSummable_iff (NeZero.ne N) χ).mpr hs
  have hO : (fun n ↦ ∑ k ∈ Icc 1 n, (↗χ : ℕ → ℂ) k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) := by
    refine IsBigO.of_bound N (Eventually.of_forall fun n ↦ ?_)
    simp only [Real.rpow_zero, norm_one, mul_one]
    exact norm_sum_Icc_le hχ n
  rw [LSeries_eq_mul_integral _ le_rfl (by linarith) hS hO]
  rfl

/-- The integral representation on `Re s > 0`. -/
private theorem LFunction_eq_integral_hcsp_sol [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = s * ∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1)) := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF : DifferentiableOn ℂ (fun z ↦ z * mellin (g χ) (-z)) U := by
    intro z hz
    refine (differentiableAt_id.mul ?_).differentiableWithinAt
    exact (differentiableAt_mellin_g hχ hz).comp z differentiableAt_id.neg
  have hL : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hconv : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by simp [hU]
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds 2] fun z ↦ z * mellin (g χ) (-z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries_eq_integral hχ hz,
      integral_eq_mellin]
  have := (hL.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hF.analyticOnNhd hUo)
    hconv h2 hev hs
  rw [this, integral_eq_mellin]

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LFunction_eq_integral : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.LFunction_eq_integral_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.LFunction_eq_integral_hcsp_sol
