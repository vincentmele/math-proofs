/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.term_principal_le`, Prove2Me theorem e2896d4c-ad41-5d14-bcfb-813cb3a871f5
  https://prove2.me/theorems/e2896d4c-ad41-5d14-bcfb-813cb3a871f5
Submission 659f45af-e79e-4b19-846b-10e7d8932d47 by vincentmele,
  submitted 2026-12-22 13:33 UTC, accepted 2026-12-22 13:33 UTC.
Statement by vincentmele, published 2026-12-22 13:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:33 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_principal_le`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Batteries.Tactic.Lemma
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_ZeroFree.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter

open scoped LSeries.notation

/-- Termwise, twisting by the principal character only drops nonnegative terms. -/
private lemma term_principal_le_hcsp_sol {N : ℕ} (σ : ℝ) (n : ℕ) :
    (LSeries.term (↗(1 : DirichletCharacter ℂ N) * ↗ArithmeticFunction.vonMangoldt) σ n).re ≤
      (LSeries.term ↗ArithmeticFunction.vonMangoldt σ n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e1 : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
  rw [e1]
  have ha : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hn0 σ
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have r2 : ((ArithmeticFunction.vonMangoldt n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)).re =
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [r2]
  by_cases hu : IsUnit (n : ZMod N)
  · have h1 : (1 : DirichletCharacter ℂ N) n = 1 := by simp [MulChar.one_apply hu]
    rw [h1, one_mul, r2]
  · have h0 : (1 : DirichletCharacter ℂ N) n = 0 := MulChar.map_nonunit _ hu
    rw [h0, zero_mul, zero_div, zero_re]
    exact div_nonneg hL ha.le

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_principal_le : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.term_principal_le_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.term_principal_le_hcsp_sol
