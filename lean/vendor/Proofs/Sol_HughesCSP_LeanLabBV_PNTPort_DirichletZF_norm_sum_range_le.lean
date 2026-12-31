/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_sum_range_le`, Prove2Me theorem 9abeae48-147d-5fea-b710-ce90bcf61e4a
  https://prove2.me/theorems/9abeae48-147d-5fea-b710-ce90bcf61e4a
Submission ad8e26d1-b19c-4953-8a81-adbc225a9320 by vincentmele,
  submitted 2026-12-22 13:29 UTC, accepted 2026-12-22 13:30 UTC.
Statement by vincentmele, published 2026-12-22 13:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_range_le`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_sum_range_shift_of_periodic
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_Growth.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Finset Filter Asymptotics MeasureTheory Set

open scoped LSeries.notation

variable {N : ℕ}

/-- A full period of a non-principal character sums to zero. -/
private lemma sum_range_eq_zero [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∑ k ∈ range N, χ k = 0 := by
  rw [← MulChar.sum_eq_zero_of_ne_one hχ]
  refine sum_nbij' (fun i : ℕ ↦ (i : ZMod N)) (fun a ↦ a.val) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact mem_univ _
  · intro a _; exact mem_range.mpr (ZMod.val_lt a)
  · intro i hi; exact ZMod.val_cast_of_lt (mem_range.mp hi)
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro i _; rfl

/-- Partial sums of a non-principal character are at most `N` in norm. -/
private lemma norm_sum_range_le_hcsp_sol [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range n, χ k‖ ≤ N := by
  have hper : ∀ m, ∑ k ∈ range (m + N), χ k = ∑ k ∈ range m, χ k := by
    intro m
    rw [sum_range_add, sum_range_shift_of_periodic (fun k ↦ χ k)
      (fun k ↦ by simp) m, sum_range_eq_zero hχ, add_zero]
  have hmod : ∀ n, ∑ k ∈ range n, χ k = ∑ k ∈ range (n % N), χ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < N
      · rw [Nat.mod_eq_of_lt hn]
      · push Not at hn
        have hN := Nat.pos_of_ne_zero (NeZero.ne N)
        have e : n = (n - N) + N := by omega
        rw [e, hper, ih _ (by omega), Nat.add_mod_right]
  rw [hmod]
  calc ‖∑ k ∈ range (n % N), χ k‖ ≤ ∑ k ∈ range (n % N), ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (n % N), (1 : ℝ) := sum_le_sum fun k _ ↦ DirichletCharacter.norm_le_one χ k
    _ = (n % N : ℕ) := by simp
    _ ≤ N := by exact_mod_cast (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))).le

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_range_le : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_sum_range_le_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_sum_range_le_hcsp_sol
