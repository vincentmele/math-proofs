/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.im_eq_zero_of_sq`, Prove2Me theorem 22dc1fbf-9990-5024-a1a6-bd9dbeeccdfd
  https://prove2.me/theorems/22dc1fbf-9990-5024-a1a6-bd9dbeeccdfd
Submission 29daa3e9-07ad-4e4a-a1cf-b49624a51c52 by vincentmele,
  submitted 2026-12-22 13:34 UTC, accepted 2026-12-22 13:34 UTC.
Statement by vincentmele, published 2026-12-22 13:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_im_eq_zero_of_sq`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_ZeroFreeReal
import Batteries.Tactic.Lemma
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_Exceptional.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

private lemma im_eq_zero_of_sq_hcsp_sol {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (n : ℕ) :
    (χ n).im = 0 := by
  have h : (χ n) ^ 2 = (1 : DirichletCharacter ℂ N) n := by
    rw [← hχ2]; simp [pow_two]
  set z := χ n
  have hz : z ^ 2 = 0 ∨ z ^ 2 = 1 := by
    rw [h]
    by_cases hu : IsUnit (n : ZMod N)
    · right; exact MulChar.one_apply hu
    · left; exact MulChar.map_nonunit _ hu
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [pow_two, mul_re]; ring
  have him : (z ^ 2).im = 2 * z.re * z.im := by rw [pow_two, mul_im]; ring
  rcases hz with h0 | h1
  · rw [h0] at hre him
    simp at hre him
    rcases him with h | h
    · rw [h] at hre; nlinarith [sq_nonneg z.im]
    · exact h
  · rw [h1] at hre him
    simp at hre him
    rcases him with h | h
    · rw [h] at hre; nlinarith [sq_nonneg z.im]
    · exact h

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_im_eq_zero_of_sq : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.im_eq_zero_of_sq_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.im_eq_zero_of_sq_hcsp_sol
