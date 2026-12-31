/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.JointResidue1145.class_error`, Prove2Me theorem 3a555fe0-e451-575f-a2c3-11feb8cc2a1c
  https://prove2.me/theorems/3a555fe0-e451-575f-a2c3-11feb8cc2a1c
Submission 09c87bd0-f5f7-4aa6-93f4-181c6f362968 by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC.
Statement by vincentmele, published 2026-12-21 22:29 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_JointResidue1145_class_error`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Mathlib

set_option maxSynthPendingDepth 3

-- from JointResidue1145.lean
namespace HughesCSP

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

noncomputable section

namespace JointResidue1145

/-- One residue class has discrepancy at most one on `(Y1, Y2]` (reversed endpoints included). -/
private theorem class_error_hcsp_sol (Y1 Y2 d v : ℕ) (hd : 0 < d) :
    |((((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℕ) : ℝ) -
      ((Y2 - Y1 : ℕ) : ℝ) / d| ≤ 1 := by
  have hq : |((((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℕ) : ℚ) -
      ((Y2 - Y1 : ℕ) : ℚ) / d| ≤ 1 := by
    by_cases hle : Y1 ≤ Y2
    · have hdq : (0 : ℚ) < d := by exact_mod_cast hd
      have hxy : ((Y1 : ℚ) - v) / d ≤ ((Y2 : ℚ) - v) / d := by gcongr
      have hc := Nat.Ioc_filter_modEq_card Y1 Y2 hd v
      rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))] at hc
      have hcq : (((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℚ) =
          (⌊((Y2 : ℚ) - v) / d⌋ : ℚ) - (⌊((Y1 : ℚ) - v) / d⌋ : ℚ) := by
        exact_mod_cast hc
      have hx1 := Int.floor_le (((Y1 : ℚ) - v) / d)
      have hx2 := Int.lt_floor_add_one (((Y1 : ℚ) - v) / d)
      have hy1 := Int.floor_le (((Y2 : ℚ) - v) / d)
      have hy2 := Int.lt_floor_add_one (((Y2 : ℚ) - v) / d)
      rw [hcq, Nat.cast_sub hle, abs_le]
      have heq : ((Y2 : ℚ) - Y1) / d = ((Y2 : ℚ) - v) / d - ((Y1 : ℚ) - v) / d := by ring
      rw [heq]
      constructor <;> linarith
    · have he : Ioc Y1 Y2 = ∅ := Ioc_eq_empty (by omega)
      simp [he, Nat.sub_eq_zero_of_le (by omega : Y2 ≤ Y1)]
  have hreal := (Rat.cast_le (K := ℝ)).mpr hq
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using hreal

end JointResidue1145
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_JointResidue1145_class_error : type_of% @HughesCSP.JointResidue1145.class_error_hcsp_sol := @HughesCSP.JointResidue1145.class_error_hcsp_sol
