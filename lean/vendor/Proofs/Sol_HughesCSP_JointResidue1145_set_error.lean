/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.JointResidue1145.set_error`, Prove2Me theorem 9182513d-2982-526d-aa49-0b4ac341f5bf
  https://prove2.me/theorems/9182513d-2982-526d-aa49-0b4ac341f5bf
Submission e7f5deba-8500-4ee4-bad4-460cdfd3b99a by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC.
Statement by vincentmele, published 2026-12-21 22:29 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_JointResidue1145_set_error`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Theorems.Thm_HughesCSP_JointResidue1145_class_error
import Mathlib

set_option maxSynthPendingDepth 3

-- from JointResidue1145.lean
namespace HughesCSP

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

noncomputable section

namespace JointResidue1145

/-- A set `R` of residues modulo `d`: discrepancy at most `|R|` on `(Y1, Y2]`. -/
private theorem set_error_hcsp_sol (Y1 Y2 d : ℕ) (hd : 0 < d) (R : Finset ℕ) (hR : R ⊆ range d) :
    |(((Ioc Y1 Y2).filter (fun n => n % d ∈ R)).card : ℝ) -
      (R.card : ℝ) * (((Y2 - Y1 : ℕ) : ℝ) / d)| ≤ R.card := by
  have hfib : ((Ioc Y1 Y2).filter (fun n => n % d ∈ R)).card =
      ∑ v ∈ R, ((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun n => n % d) (t := R)
      (fun n hn => mem_coe.mpr (mem_filter.mp (mem_coe.mp hn)).2)]
    refine sum_congr rfl fun v hv => ?_
    have hvd : v < d := mem_range.mp (hR hv)
    rw [filter_filter]
    congr 1
    ext n
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hvd]
    constructor
    · rintro ⟨hn, -, h⟩; exact ⟨hn, h⟩
    · rintro ⟨hn, h⟩; exact ⟨hn, h ▸ hv, h⟩
  rw [hfib]
  push_cast
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  calc |∑ v ∈ R, ((((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℝ) -
        ((Y2 - Y1 : ℕ) : ℝ) / d)|
      ≤ ∑ v ∈ R, |((((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℝ) -
        ((Y2 - Y1 : ℕ) : ℝ) / d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ R, (1 : ℝ) := sum_le_sum fun v _ => class_error Y1 Y2 d v hd
    _ = R.card := by simp

end JointResidue1145
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_JointResidue1145_set_error : type_of% @HughesCSP.JointResidue1145.set_error_hcsp_sol := @HughesCSP.JointResidue1145.set_error_hcsp_sol
