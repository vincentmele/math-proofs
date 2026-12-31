/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.three_four_one`, Prove2Me theorem 36091949-9b8f-57f6-90a5-013c877178a8
  https://prove2.me/theorems/36091949-9b8f-57f6-90a5-013c877178a8
Submission 56a89964-9cd2-48f4-aafe-f707b1f7c566 by vincentmele,
  submitted 2026-12-22 13:24 UTC, accepted 2026-12-22 13:24 UTC.
Statement by vincentmele, published 2026-12-22 13:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:24 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one_LSeries
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_ThreeFourOne.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex LSeries ArithmeticFunction DirichletCharacter

open scoped LSeries.notation

/-- The 3-4-1 inequality for `-L'/L`, `σ > 1`. -/
private theorem three_four_one_hcsp_sol {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ
          / LFunction (1 : DirichletCharacter ℂ N) σ).re
      + 4 * (-deriv (LFunction χ) (σ + t * I) / LFunction χ (σ + t * I)).re
      + (-deriv (LFunction (χ ^ 2)) (σ + 2 * t * I) / LFunction (χ ^ 2) (σ + 2 * t * I)).re := by
  have key := three_four_one_LSeries χ hσ t
  have hre : ∀ u : ℝ, 1 < ((σ : ℂ) + u * I).re := fun u ↦ by simpa using hσ
  have conv : ∀ (ψ : DirichletCharacter ℂ N) (s : ℂ), 1 < s.re →
      -deriv (LFunction ψ) s / LFunction ψ s = L (↗ψ * ↗Λ) s := by
    intro ψ s hs
    rw [LSeries_twist_vonMangoldt_eq ψ hs, LFunction_eq_LSeries ψ hs]
    congr 2
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact LFunction_eq_LSeries ψ hz
  rw [conv _ _ (by simpa using hσ), conv _ _ (by simpa using hre t),
    conv _ _ (by simpa using hre (2 * t))]
  · exact key

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.three_four_one_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.three_four_one_hcsp_sol
