/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.term_comb_nonneg`, Prove2Me theorem 6d783c38-aeb9-5ae6-bc4c-a15fccf798a1
  https://prove2.me/theorems/6d783c38-aeb9-5ae6-bc4c-a15fccf798a1
Submission 4305565c-b06c-44ba-a414-47d22cfcbcce by vincentmele,
  submitted 2026-12-22 13:24 UTC, accepted 2026-12-22 13:24 UTC.
Statement by vincentmele, published 2026-12-22 13:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:24 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_comb_nonneg`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_ThreeFourOne.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex LSeries ArithmeticFunction DirichletCharacter

open scoped LSeries.notation

/-- `3 + 4 Re z + Re z² ≥ 0` on the unit circle. -/
private lemma three_four_one_unit {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have h2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [pow_two, Complex.mul_re]; ring
  rw [h2]
  nlinarith [sq_nonneg (z.re + 1)]

/-- The real part of the `n`-th term of the combination, as a real number. -/
private lemma term_comb_nonneg_hcsp_sol {N : ℕ} (χ : DirichletCharacter ℂ N) (σ : ℝ) (t : ℝ)
    (n : ℕ) :
    0 ≤ 3 * (term (↗(1 : DirichletCharacter ℂ N) * ↗Λ) σ n).re
      + 4 * (term (↗χ * ↗Λ) (σ + t * I) n).re
      + (term (↗(χ ^ 2) * ↗Λ) (σ + 2 * t * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [term_of_ne_zero hn, Pi.mul_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  -- `n^{-(σ + it)} = n^{-σ} · n^{-it}`
  have hsplit : ∀ u : ℝ, ((n : ℂ) ^ ((σ : ℂ) + u * I)) =
      ((n : ℝ) ^ σ : ℝ) * (n : ℂ) ^ ((u : ℂ) * I) := by
    intro u
    rw [Complex.cpow_add _ _ (by exact_mod_cast hn), ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow hn0.le]
  set a : ℝ := (n : ℝ) ^ σ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hn0 σ
  set w : ℂ := (n : ℂ) ^ ((t : ℂ) * I) with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    simp
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw1; simp at hw1
  have hw2 : (n : ℂ) ^ (((2 * t : ℝ) : ℂ) * I) = w ^ 2 := by
    rw [hw, ← Complex.cpow_nat_mul]
    push_cast; ring_nf
  set Lv : ℝ := Λ n with hL
  have hL0 : 0 ≤ Lv := vonMangoldt_nonneg
  have e1 : (n : ℂ) ^ (σ : ℂ) = (a : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
  have e2 : (n : ℂ) ^ ((σ : ℂ) + t * I) = (a : ℂ) * w := hsplit t
  have e3 : (n : ℂ) ^ ((σ : ℂ) + 2 * t * I) = (a : ℂ) * w ^ 2 := by
    have := hsplit (2 * t); push_cast at this; rw [this]
    congr 1; rw [← hw2]; push_cast; ring_nf
  rw [e1, e2, e3]
  by_cases hu : IsUnit (n : ZMod N)
  · have h1 : (1 : DirichletCharacter ℂ N) n = 1 := by
      simp [MulChar.one_apply hu]
    have hχ : ‖χ n‖ = 1 := by
      have := χ.unit_norm_eq_one hu.unit
      rwa [IsUnit.unit_spec] at this
    have hχ2 : (χ ^ 2) n = (χ n) ^ 2 := by simp [pow_two]
    rw [h1, hχ2]
    set z : ℂ := χ n * w⁻¹ with hz
    have hz1 : ‖z‖ = 1 := by simp [hz, hχ, hw1]
    have key := three_four_one_unit hz1
    have r1 : (1 * (Lv : ℂ) / (a : ℂ)).re = Lv / a := by
      rw [one_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    have r2 : (χ n * (Lv : ℂ) / ((a : ℂ) * w)).re = Lv / a * z.re := by
      rw [hz]
      have : χ n * (Lv : ℂ) / ((a : ℂ) * w) = ((Lv / a : ℝ) : ℂ) * (χ n * w⁻¹) := by
        push_cast; field_simp
      rw [this, Complex.re_ofReal_mul]
    have r3 : ((χ n) ^ 2 * (Lv : ℂ) / ((a : ℂ) * w ^ 2)).re = Lv / a * (z ^ 2).re := by
      rw [hz]
      have : (χ n) ^ 2 * (Lv : ℂ) / ((a : ℂ) * w ^ 2) = ((Lv / a : ℝ) : ℂ) * (χ n * w⁻¹) ^ 2 := by
        push_cast; field_simp
      rw [this, Complex.re_ofReal_mul]
    rw [r1, r2, r3]
    have hLa : 0 ≤ Lv / a := div_nonneg hL0 ha0.le
    nlinarith [mul_nonneg hLa key]
  · have h0 : ∀ ψ : DirichletCharacter ℂ N, ψ n = 0 := fun ψ ↦ ψ.map_nonunit hu
    simp [h0]

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_comb_nonneg : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.term_comb_nonneg_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.term_comb_nonneg_hcsp_sol
