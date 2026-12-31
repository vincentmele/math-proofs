/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_sum_Icc_le`, Prove2Me theorem 63f61ee7-45c3-5146-b628-29a0792d6e76
  https://prove2.me/theorems/63f61ee7-45c3-5146-b628-29a0792d6e76
Submission 2c6bcab5-4330-4ccc-a38d-f04c52d8a42c by vincentmele,
  submitted 2026-12-22 13:29 UTC, accepted 2026-12-22 13:30 UTC.
Statement by vincentmele, published 2026-12-22 13:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_Icc_le`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_range_le
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_Growth.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Finset Filter Asymptotics MeasureTheory Set

open scoped LSeries.notation

variable {N : ℕ}

/-- The same over `Icc 1 n`. -/
private lemma norm_sum_Icc_le_hcsp_sol [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ k‖ ≤ N := by
  have h0 : ∑ k ∈ range (n + 1), χ k = χ 0 + ∑ k ∈ Icc 1 n, χ k := by
    rw [sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.cast_zero]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
  have hz : χ (0 : ZMod N) = 0 ∨ N = 1 := by
    rcases eq_or_ne N 1 with h | h
    · exact Or.inr h
    · left
      have : ¬ IsUnit (0 : ZMod N) := by
        have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr h
        exact not_isUnit_zero
      exact χ.map_nonunit this
  rcases hz with hz | hN
  · have := norm_sum_range_le hχ (n + 1)
    rwa [h0, hz, zero_add] at this
  · subst hN
    exact absurd (Subsingleton.elim χ 1) hχ

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_Icc_le : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_sum_Icc_le_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_sum_Icc_le_hcsp_sol
