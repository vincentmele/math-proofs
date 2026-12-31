/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.three_four_one_LSeries`, Prove2Me theorem 848be912-2e2f-5fe2-b719-47a5f1924435
  https://prove2.me/theorems/848be912-2e2f-5fe2-b719-47a5f1924435
Submission 62eca5b0-995d-4fd6-b71e-af884b11fd11 by vincentmele,
  submitted 2026-12-22 13:24 UTC, accepted 2026-12-22 13:24 UTC.
Statement by vincentmele, published 2026-12-22 13:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:24 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one_LSeries`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_comb_nonneg
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_ThreeFourOne.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex LSeries ArithmeticFunction DirichletCharacter

open scoped LSeries.notation

/-- The 3-4-1 inequality for the twisted von Mangoldt L-series, `σ > 1`. -/
private theorem three_four_one_LSeries_hcsp_sol {N : ℕ} (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    0 ≤ 3 * (L (↗(1 : DirichletCharacter ℂ N) * ↗Λ) σ).re
      + 4 * (L (↗χ * ↗Λ) (σ + t * I)).re
      + (L (↗(χ ^ 2) * ↗Λ) (σ + 2 * t * I)).re := by
  have s1 : LSeriesSummable (↗(1 : DirichletCharacter ℂ N) * ↗Λ) σ :=
    LSeriesSummable_twist_vonMangoldt _ (by simpa using hσ)
  have s2 : LSeriesSummable (↗χ * ↗Λ) (σ + t * I) :=
    LSeriesSummable_twist_vonMangoldt _ (by simpa using hσ)
  have s3 : LSeriesSummable (↗(χ ^ 2) * ↗Λ) (σ + 2 * t * I) :=
    LSeriesSummable_twist_vonMangoldt _ (by simpa using hσ)
  simp only [LSeries]
  rw [Complex.re_tsum s1, Complex.re_tsum s2, Complex.re_tsum s3,
    ← tsum_mul_left, ← tsum_mul_left]
  have r1 := (Complex.reCLM.summable s1).mul_left 3
  have r2 := (Complex.reCLM.summable s2).mul_left 4
  have r3 := Complex.reCLM.summable s3
  simp only [Complex.reCLM_apply] at r1 r2 r3
  rw [← r1.tsum_add r2, ← (r1.add r2).tsum_add r3]
  exact tsum_nonneg fun n ↦ term_comb_nonneg χ σ t n

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one_LSeries : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.three_four_one_LSeries_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.three_four_one_LSeries_hcsp_sol
