/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.box_zero_bound`, Prove2Me theorem eace115f-fddb-50dd-acf6-496536440e12
  https://prove2.me/theorems/eace115f-fddb-50dd-acf6-496536440e12
Submission 09f216e3-4036-4e9e-a3c5-3fb5d8ec030a by vincentmele,
  submitted 2026-12-22 13:35 UTC, accepted 2026-12-22 13:36 UTC.
Statement by vincentmele, published 2026-12-22 13:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_box_zero_bound`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_ZeroFreeReal
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shift_with_sum
import Batteries.Tactic.Lemma
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_LogDeriv.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric

open scoped LSeries.notation ArithmeticFunction.Moebius

variable {N : ℕ} [NeZero N]

private lemma re_natCast_div_nonneg (n : ℕ) {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ ((n : ℂ) / w).re := by
  rw [Complex.div_re]
  simp only [natCast_re, natCast_im, zero_mul, add_zero, zero_div]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) hw) (normSq_nonneg w)

private lemma one_le_order {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ}
    (hρ : fShift χ t ρ = 0) : 1 ≤ analyticOrderNatAt (fShift χ t) ρ := by
  simp only [Nat.one_le_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero,
    analyticOrderAt_eq_zero, analyticOrderAt_eq_top, not_or, not_not]
  refine ⟨⟨fShift_analyticAt hχ t ρ, hρ⟩, fun h ↦ ?_⟩
  have hU : AnalyticOnNhd ℂ (fShift χ t) univ := fun z _ ↦ fShift_analyticAt hχ t z
  have := hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ρ)
    (by simpa [EventuallyEq] using h) (mem_univ 0)
  exact fShift_zero_ne χ t this

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

-- from LeanLabBV_PNTPort_DirichletZF_Page.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

private lemma mem_Tset {χ : DirichletCharacter ℂ N} {hχ : χ ≠ 1} {t : ℝ} {ρ : ℂ} :
    ρ ∈ Tset hχ t ↔ ‖ρ‖ ≤ 3 / 4 ∧ fShift χ t ρ = 0 := by
  simp [Tset, SetOfZeros]

private lemma re_lt_of_mem_Tset {χ : DirichletCharacter ℂ N} {hχ : χ ≠ 1} {t : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ Tset hχ t) : ρ.re + 3 / 2 < 1 := by
  have h := (mem_Tset.mp hρ).2
  by_contra hc; push Not at hc
  refine DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) ?_ h
  rw [add_re, re_c]; exact hc

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

-- from LeanLabBV_PNTPort_DirichletZF_Exceptional.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

private lemma mem_Tset_of_box {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {η : ℝ} (hη : η ≤ 1 / 31)
    {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) (hb : 1 - η ≤ ρ.re) (hg : |ρ.im| ≤ η) :
    ρ - 3 / 2 ∈ Tset hχ 0 := by
  have hβ1 : ρ.re < 1 := by
    by_contra hcc; push Not at hcc
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcc hρ
  rw [mem_Tset]
  refine ⟨?_, ?_⟩
  · have e : ρ - 3 / 2 = ((ρ.re - 3 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e]
    calc ‖((ρ.re - 3 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I‖
        ≤ ‖((ρ.re - 3 / 2 : ℝ) : ℂ)‖ + ‖(ρ.im : ℂ) * I‖ := norm_add_le _ _
      _ = |ρ.re - 3 / 2| + |ρ.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 / 4 := by rw [abs_of_neg (by linarith)]; linarith
  · show DirichletCharacter.LFunction χ (ρ - 3 / 2 + ((3 : ℂ) / 2 + I * ((0 : ℝ) : ℂ))) = 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_add_cancel]; exact hρ

/-- A zero in the box pushes `-Re L'/L(1 + 2η)` down by `4/(15η)`. -/
private theorem box_zero_bound_hcsp_sol {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / 31) {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) (hb : 1 - η ≤ ρ.re)
    (hg : |ρ.im| ≤ η) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + 2 * η) /
        DirichletCharacter.LFunction χ (1 + 2 * η)).re ≤
      K0 * Real.log (Bt N 0) - 4 / (15 * η) := by
  set d : ℝ := 2 * η with hd
  have hd0 : d ∈ Ioo 0 1 := ⟨by positivity, by linarith⟩
  have b1 := shift_with_sum hχ 0 hd0
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at b1
  set w : ℂ → ℂ := fun ρ ↦ (analyticOrderNatAt (fShift χ 0) ρ : ℂ) / ((d : ℂ) - 1 / 2 - ρ)
  have hterm : ∀ ρ ∈ Tset hχ 0, 0 ≤ (w ρ).re := by
    intro ρ hρ
    refine re_natCast_div_nonneg _ ?_
    have := re_lt_of_mem_Tset hρ
    simp; linarith [hd0.1]
  have hmem := mem_Tset_of_box hχ hη hρ hb hg
  have hord : 1 ≤ analyticOrderNatAt (fShift χ 0) (ρ - 3 / 2) := by
    refine one_le_order hχ 0 ?_
    show DirichletCharacter.LFunction χ (ρ - 3 / 2 + ((3 : ℂ) / 2 + I * ((0 : ℝ) : ℂ))) = 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_add_cancel]; exact hρ
  have hβ1 := re_lt_of_mem_Tset hmem
  have hone : 4 / (15 * η) ≤ (w (ρ - 3 / 2)).re := by
    set a : ℝ := d - 1 / 2 - (ρ - 3 / 2).re
    have hre : (ρ - 3 / 2).re = ρ.re - 3 / 2 := by simp
    have him : (ρ - 3 / 2).im = ρ.im := by simp
    have ha1 : 2 * η < a := by simp only [a]; rw [hre] at hβ1 ⊢; linarith
    have ha2 : a ≤ 3 * η := by simp only [a]; rw [hre]; linarith
    have hb2 : ρ.im ^ 2 ≤ a ^ 2 / 4 := by
      have : |ρ.im| ≤ a / 2 := by linarith
      nlinarith [sq_abs ρ.im, abs_nonneg ρ.im]
    have hw : (w (ρ - 3 / 2)).re =
        (analyticOrderNatAt (fShift χ 0) (ρ - 3 / 2) : ℝ) * a / (a ^ 2 + ρ.im ^ 2) := by
      simp only [w, Complex.div_re, natCast_re, natCast_im, zero_mul, add_zero,
        Complex.normSq_apply]
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im, div_ofNat_re,
        div_ofNat_im, zero_sub, zero_div, re_ofNat, im_ofNat, a, hre, him]
      ring
    rw [hw]
    have hapos : 0 < a := by linarith
    have hm1 : (1 : ℝ) ≤ analyticOrderNatAt (fShift χ 0) (ρ - 3 / 2) := by exact_mod_cast hord
    have hden : 0 < a ^ 2 + ρ.im ^ 2 := by positivity
    have h1 : 4 / (15 * η) ≤ a / (a ^ 2 + ρ.im ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden]; nlinarith
    have h2 : a / (a ^ 2 + ρ.im ^ 2) ≤
        (analyticOrderNatAt (fShift χ 0) (ρ - 3 / 2) : ℝ) * a / (a ^ 2 + ρ.im ^ 2) := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left (div_nonneg hapos.le hden.le) hm1
    linarith
  have hsum : 4 / (15 * η) ≤ (∑ ρ ∈ Tset hχ 0, w ρ).re := by
    rw [Complex.re_sum]
    exact hone.trans (Finset.single_le_sum (f := fun ρ ↦ (w ρ).re) hterm hmem)
  have hc : (1 : ℂ) + 2 * (η : ℂ) = 1 + (d : ℂ) := by rw [hd]; push_cast; ring
  rw [hc]
  change _ ≤ K0 * Real.log (Bt N 0) - (∑ ρ ∈ Tset hχ 0, w ρ).re at b1
  linarith

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_box_zero_bound : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.box_zero_bound_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.box_zero_bound_hcsp_sol
