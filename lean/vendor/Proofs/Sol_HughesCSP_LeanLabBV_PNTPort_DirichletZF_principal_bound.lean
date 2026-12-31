/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.principal_bound`, Prove2Me theorem fd3349fc-7bcd-5285-a622-87d2d2f9f024
  https://prove2.me/theorems/fd3349fc-7bcd-5285-a622-87d2d2f9f024
Submission d4be8747-2d19-496c-84ee-1861b21b2bb0 by vincentmele,
  submitted 2026-12-22 13:33 UTC, accepted 2026-12-22 13:33 UTC.
Statement by vincentmele, published 2026-12-22 13:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:33 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_principal_bound`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_principal_le
import Batteries.Tactic.Lemma
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_ZeroFree.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter

open scoped LSeries.notation

private lemma neg_logDeriv_eq_LSeries {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
      LSeries (↗ψ * ↗ArithmeticFunction.vonMangoldt) s := by
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs,
    DirichletCharacter.LFunction_eq_LSeries ψ hs]
  congr 2
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  exact DirichletCharacter.LFunction_eq_LSeries ψ hz

/-- `-Re L'/L(1 + d, χ₀) ≤ 1/d + A`, uniformly in the modulus. -/
private theorem principal_bound_hcsp_sol : ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) [NeZero N] (d : ℝ), d ∈ Ioo 0 1 →
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (1 + d) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (1 + d)).re ≤ 1 / d + A := by
  obtain ⟨C, hC, h⟩ := ShiftZeroBound
  refine ⟨C, hC, fun N _ d hd ↦ ?_⟩
  have hs : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd.1]
  have hcast : ((1 + d : ℝ) : ℂ) = 1 + d := by push_cast; ring
  have e := neg_logDeriv_eq_LSeries (1 : DirichletCharacter ℂ N) hs
  rw [hcast] at e
  rw [e]
  have hz := h d hd
  have hζ : LSeries ↗ArithmeticFunction.vonMangoldt ((1 + d : ℝ) : ℂ) =
      -deriv riemannZeta (1 + d) / riemannZeta (1 + d) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, hcast]
  have s1 : LSeriesSummable (↗(1 : DirichletCharacter ℂ N) * ↗ArithmeticFunction.vonMangoldt)
      ((1 + d : ℝ) : ℂ) := DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ hs
  have s2 : LSeriesSummable ↗ArithmeticFunction.vonMangoldt ((1 + d : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hle : (LSeries (↗(1 : DirichletCharacter ℂ N) * ↗ArithmeticFunction.vonMangoldt)
      ((1 + d : ℝ) : ℂ)).re ≤ (LSeries ↗ArithmeticFunction.vonMangoldt ((1 + d : ℝ) : ℂ)).re := by
    simp only [LSeries]
    rw [Complex.re_tsum s1, Complex.re_tsum s2]
    exact (Complex.reCLM.summable s1).tsum_le_tsum (fun n ↦ term_principal_le (1 + d) n)
      (Complex.reCLM.summable s2)
  rw [hζ, hcast] at hle
  rw [neg_div, neg_re] at hle
  linarith

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_principal_bound : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.principal_bound_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.principal_bound_hcsp_sol
