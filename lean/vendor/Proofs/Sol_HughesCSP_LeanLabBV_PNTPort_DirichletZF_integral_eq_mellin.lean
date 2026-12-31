/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.integral_eq_mellin`, Prove2Me theorem 9f540dc2-3ebd-5abe-a785-31fe8255687d
  https://prove2.me/theorems/9f540dc2-3ebd-5abe-a785-31fe8255687d
Submission f1b04e9b-3f03-4197-a71b-719d2a665c38 by vincentmele,
  submitted 2026-12-22 13:25 UTC, accepted 2026-12-22 13:26 UTC.
Statement by vincentmele, published 2026-12-22 13:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_integral_eq_mellin`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_Growth.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Finset Filter Asymptotics MeasureTheory Set

open scoped LSeries.notation

variable {N : ℕ}

/-- The integral in the representation, as a Mellin transform. -/
private lemma integral_eq_mellin_hcsp_sol (χ : DirichletCharacter ℂ N) (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1)) = mellin (g χ) (-s) := by
  rw [mellin]
  have : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • g χ t =
      (Ioi (1 : ℝ)).indicator (fun t ↦ A χ t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem ht, smul_eq_mul]
      rw [mul_comm]; congr 2; ring
    · simp [g, indicator_of_notMem ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi]
  simp

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_integral_eq_mellin : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.integral_eq_mellin_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.integral_eq_mellin_hcsp_sol
