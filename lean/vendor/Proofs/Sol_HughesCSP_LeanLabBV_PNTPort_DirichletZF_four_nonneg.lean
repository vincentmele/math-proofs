/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.four_nonneg`, Prove2Me theorem 3af77865-4193-5f7b-b2d2-4259e79e4d96
  https://prove2.me/theorems/3af77865-4193-5f7b-b2d2-4259e79e4d96
Submission a73d6469-39ac-4927-a58d-fc5088787608 by vincentmele,
  submitted 2026-12-22 13:34 UTC, accepted 2026-12-22 13:35 UTC.
Statement by vincentmele, published 2026-12-22 13:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:35 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_four_nonneg`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_ZeroFreeReal
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_im_eq_zero_of_sq
import Batteries.Tactic.Lemma
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_Exceptional.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The four-term positivity for two real characters. -/
private lemma four_nonneg_hcsp_sol {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (LSeries ↗ArithmeticFunction.vonMangoldt σ).re +
      (LSeries (↗χ₁ * ↗ArithmeticFunction.vonMangoldt) σ).re +
      (LSeries (↗χ₂ * ↗ArithmeticFunction.vonMangoldt) σ).re +
      (LSeries (↗(χ₁ * χ₂) * ↗ArithmeticFunction.vonMangoldt) σ).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have s0 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have s1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hs
  have s2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hs
  have s3 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ₁ * χ₂) hs
  simp only [LSeries]
  rw [Complex.re_tsum s0, Complex.re_tsum s1, Complex.re_tsum s2, Complex.re_tsum s3]
  have r0 := Complex.reCLM.summable s0
  have r1 := Complex.reCLM.summable s1
  have r2 := Complex.reCLM.summable s2
  have r3 := Complex.reCLM.summable s3
  simp only [Complex.reCLM_apply] at r0 r1 r2 r3
  rw [← r0.tsum_add r1, ← (r0.add r1).tsum_add r2, ← ((r0.add r1).add r2).tsum_add r3]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e1 : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
  rw [e1]
  set a : ℝ := (n : ℝ) ^ σ
  have ha : 0 < a := Real.rpow_pos_of_pos hn0 σ
  set Lv : ℝ := ArithmeticFunction.vonMangoldt n
  have hL : 0 ≤ Lv := ArithmeticFunction.vonMangoldt_nonneg
  have r : ∀ z : ℂ, (z * (Lv : ℂ) / (a : ℂ)).re = Lv / a * z.re := by
    intro z
    have : z * (Lv : ℂ) / (a : ℂ) = ((Lv / a : ℝ) : ℂ) * z := by push_cast; field_simp
    rw [this, Complex.re_ofReal_mul]
  have r0' : ((Lv : ℂ) / (a : ℂ)).re = Lv / a := by
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [r0', r, r, r]
  have hmul : ((χ₁ * χ₂) n).re = (χ₁ n).re * (χ₂ n).re := by
    rw [MulChar.mul_apply, mul_re, im_eq_zero_of_sq h1, im_eq_zero_of_sq h2]; ring
  rw [hmul]
  have hb1 : -1 ≤ (χ₁ n).re := by
    have := (Complex.abs_re_le_norm (χ₁ n)).trans (χ₁.norm_le_one n)
    linarith [(abs_le.mp this).1]
  have hb2 : -1 ≤ (χ₂ n).re := by
    have := (Complex.abs_re_le_norm (χ₂ n)).trans (χ₂.norm_le_one n)
    linarith [(abs_le.mp this).1]
  have hLa : 0 ≤ Lv / a := div_nonneg hL ha.le
  have : 0 ≤ (1 + (χ₁ n).re) * (1 + (χ₂ n).re) := mul_nonneg (by linarith) (by linarith)
  nlinarith

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_four_nonneg : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.four_nonneg_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.four_nonneg_hcsp_sol
