/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.sum_range_shift_of_periodic`, Prove2Me theorem fe158280-62e2-50a4-8789-efaa18cae772
  https://prove2.me/theorems/fe158280-62e2-50a4-8789-efaa18cae772
Submission 2a20a640-1de5-4a4d-b8b2-a51f0ab0d25d by vincentmele,
  submitted 2026-12-22 13:28 UTC, accepted 2026-12-22 13:29 UTC.
Statement by vincentmele, published 2026-12-22 13:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:29 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_sum_range_shift_of_periodic`;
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

/-- A function on `ℕ` of period `N` has the same sum over every block of `N` consecutive
integers. -/
private lemma sum_range_shift_of_periodic_hcsp_sol {M : Type*} [AddCommGroup M] (f : ℕ → M)
    (hf : ∀ n, f (n + N) = f n) (m : ℕ) :
    ∑ k ∈ range N, f (m + k) = ∑ k ∈ range N, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    obtain ⟨M', rfl⟩ : ∃ M', N = M' + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ' (fun k ↦ f (m + k))]
    have : f (m + 1 + M') = f (m + (M' + 1)) := by ring_nf
    rw [this, show m + (M' + 1) = m + (M' + 1) from rfl]
    have hp : f (m + (M' + 1)) = f m := hf m
    rw [hp]
    simp only [add_zero]
    have : ∀ k, f (m + 1 + k) = f (m + (k + 1)) := fun k ↦ by ring_nf
    simp only [this]

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_sum_range_shift_of_periodic.{u_1} : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.sum_range_shift_of_periodic_hcsp_sol.{u_1} := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.sum_range_shift_of_periodic_hcsp_sol.{u_1}
