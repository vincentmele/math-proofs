/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_LFunction_le`, Prove2Me theorem 0daf2d20-0d97-5ed6-af5e-3be716df7629
  https://prove2.me/theorems/0daf2d20-0d97-5ed6-af5e-3be716df7629
Submission c5069968-6e6c-440e-9772-7846cb23a02c by vincentmele,
  submitted 2026-12-22 13:29 UTC, accepted 2026-12-22 13:30 UTC.
Statement by vincentmele, published 2026-12-22 13:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_LFunction_le`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LFunction_eq_integral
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

/-- `‖L(s, χ)‖ ≤ N ‖s‖ / Re s` for `Re s > 0`, `χ` non-principal. -/
private theorem norm_LFunction_le_hcsp_sol [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ N * ‖s‖ / s.re := by
  rw [LFunction_eq_integral hχ hs, norm_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ (N : ℝ) * t ^ (-(s.re + 1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hle : ‖∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t in Ioi (1 : ℝ), (N : ℝ) * t ^ (-(s.re + 1)) := by
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (norm_A_le hχ t) (Real.rpow_nonneg ht0.le _)
  have hval : ∫ t in Ioi (1 : ℝ), (N : ℝ) * t ^ (-(s.re + 1)) = N / s.re := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    simp only [Real.one_rpow]
    have : s.re ≠ 0 := hs.ne'
    rw [show -(s.re + 1) + 1 = -s.re by ring]
    field_simp
  calc ‖s‖ * ‖∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * (N / s.re) := by rw [← hval]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = N * ‖s‖ / s.re := by ring

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_LFunction_le : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_LFunction_le_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_LFunction_le_hcsp_sol
