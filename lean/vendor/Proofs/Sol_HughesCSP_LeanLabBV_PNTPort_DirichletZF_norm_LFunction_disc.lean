/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_LFunction_disc`, Prove2Me theorem 34c09642-5842-5943-92de-08d9e708f009
  https://prove2.me/theorems/34c09642-5842-5943-92de-08d9e708f009
Submission f41fd19c-d0c3-489e-89ab-fcfe3cf240b9 by vincentmele,
  submitted 2026-12-22 13:31 UTC, accepted 2026-12-22 13:32 UTC.
Statement by vincentmele, published 2026-12-22 13:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_LFunction_disc`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_LFunction_le
import Batteries.Tactic.Lemma
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_LogDeriv.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric

open scoped LSeries.notation ArithmeticFunction.Moebius

variable {N : ℕ} [NeZero N]

/-- The growth bound on the disc of radius `5/6` about `3/2 + it`. -/
private lemma norm_LFunction_disc_hcsp_sol {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 5 / 6) :
    ‖DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t))‖ ≤ 2 * N * (|t| + 3) := by
  set s := z + ((3 : ℂ) / 2 + I * t) with hs
  have hzre : |z.re| ≤ 5 / 6 := (Complex.abs_re_le_norm z).trans hz
  have hre : 2 / 3 ≤ s.re := by
    rw [hs, add_re, re_c]; linarith [(abs_le.mp hzre).1]
  have hnorm : ‖s‖ ≤ |t| + 3 := by
    have h1 : ‖(3 : ℂ) / 2‖ = 3 / 2 := by
      rw [norm_div]; simp
    have h2 : ‖I * (t : ℂ)‖ = |t| := by simp
    calc ‖s‖ ≤ ‖z‖ + (‖(3 : ℂ) / 2‖ + ‖I * (t : ℂ)‖) :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ |t| + 3 := by rw [h1, h2]; linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ N * ‖s‖ / s.re :=
        norm_LFunction_le hχ (by linarith)
    _ ≤ N * (|t| + 3) / (2 / 3) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm hN) (by norm_num) hre
    _ ≤ 2 * N * (|t| + 3) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith [abs_nonneg t]

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_LFunction_disc : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_LFunction_disc_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_LFunction_disc_hcsp_sol
