/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.shiftOne_bound`, Prove2Me theorem d9ba69bd-8b60-542e-b4dc-7abfa8c9c145
  https://prove2.me/theorems/d9ba69bd-8b60-542e-b4dc-7abfa8c9c145
Submission 3da2e350-0624-41be-8b1c-dd86754e6a49 by vincentmele,
  submitted 2026-12-22 13:33 UTC, accepted 2026-12-22 13:34 UTC.
Statement by vincentmele, published 2026-12-22 13:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftOne_bound`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_logDeriv_sub_sum_le
import Batteries.Tactic.Lemma
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_LogDeriv.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric

open scoped LSeries.notation ArithmeticFunction.Moebius

variable {N : ℕ} [NeZero N]

private lemma K0_pos : 0 < K0 := by
  unfold K0
  have : 0 < Real.log ((5 / 6 : ℝ) / (4 / 5)) := Real.log_pos (by norm_num)
  have : (0 : ℝ) < (5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5 := by norm_num
  positivity

private lemma one_lt_Bt (t : ℝ) : 1 < Bt N t := by
  unfold Bt
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hZ := one_le_Z
  have ht := abs_nonneg t
  have h1 : (1 : ℝ) ≤ 2 * N * (|t| + 3) := by nlinarith
  nlinarith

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

/-- The setting of the shift bounds: `z = d - 1/2`, so `z + 3/2 + it = 1 + d + it`. -/
private lemma shift_setup {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {d : ℝ} (hd0 : d ∈ Ioo 0 1) :
    ((d : ℂ) - 1 / 2) ∈ closedBall (0 : ℂ) (2 / 3) \ SetOfZeros (4 / 5) (fShift χ t) ∧
    ((d : ℂ) - 1 / 2) + ((3 : ℂ) / 2 + I * t) = 1 + d + I * t := by
  have hn : ‖(d : ℂ) - 1 / 2‖ ≤ 1 / 2 := by
    have : (d : ℂ) - 1 / 2 = ((d - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hd0.1, hd0.2]
  have he : ((d : ℂ) - 1 / 2) + ((3 : ℂ) / 2 + I * t) = 1 + d + I * t := by ring
  refine ⟨⟨mem_closedBall_zero_iff.mpr (hn.trans (by norm_num)), fun h ↦ ?_⟩, he⟩
  have h2 := h.2
  simp only [fShift, he] at h2
  refine DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) ?_ h2
  simp; linarith [hd0.1]

/-- With a zero `ρ = β + it` of `L(s, χ)`:
`-Re L'/L(1 + d + it, χ) ≤ K₀ log B(t) + 4 - 1/(1 + d - β)`. -/
private theorem shiftOne_bound_hcsp_sol {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {d : ℝ}
    (hd0 : d ∈ Ioo 0 1) {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + d + I * ρ.im) /
        DirichletCharacter.LFunction χ (1 + d + I * ρ.im)).re ≤
      K0 * Real.log (Bt N ρ.im) + 4 - 1 / (1 + d - ρ.re) := by
  set t := ρ.im with ht
  have hβ : ρ.re < 1 := by
    by_contra hc; push Not at hc
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ
  have hpos : 0 < 1 + d - ρ.re := by linarith [hd0.1]
  obtain ⟨hz, he⟩ := shift_setup hχ t hd0
  have key := logDeriv_sub_sum_le hχ t hz
  set z : ℂ := (d : ℂ) - 1 / 2
  set c : ℂ := (3 : ℂ) / 2 + I * t
  set T := (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1)
    (fShift_finite_zeros hχ t)).toFinset
  have hd : deriv (fShift χ t) z = deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) := by
    show deriv (fun w ↦ DirichletCharacter.LFunction χ (w + ((3 : ℂ) / 2 + I * t))) z = _
    rw [deriv_comp_add_const, he]
  have hv : fShift χ t z = DirichletCharacter.LFunction χ (1 + d + I * t) := by
    show DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t)) = _
    rw [he]
  rw [hd, hv] at key
  have hterm : ∀ ρ' ∈ T, 0 ≤ ((analyticOrderNatAt (fShift χ t) ρ' : ℂ) / (z - ρ')).re := by
    intro ρ' hρ'
    refine re_natCast_div_nonneg _ ?_
    have hρ'' := (Set.Finite.mem_toFinset _).mp hρ'
    have hL : (ρ' + c).re < 1 := by
      by_contra hc
      push Not at hc
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ''.2
    rw [add_re, re_c] at hL
    simp [z]; linarith [hd0.1]
  have hmain := (Complex.re_le_norm _).trans ((norm_neg (_ : ℂ)).le.trans key)
  rw [neg_sub, sub_re] at hmain
  have hlog : 0 ≤ K0 * Real.log (Bt N t) :=
    mul_nonneg K0_pos.le (Real.log_nonneg (one_lt_Bt t).le)
  have hρc : ρ - c = ((ρ.re - 3 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [c, ht]
  by_cases hin : ‖ρ - c‖ ≤ 3 / 4
  · have hmem : ρ - c ∈ T := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨hin, ?_⟩
      show DirichletCharacter.LFunction χ (ρ - c + c) = 0
      rw [sub_add_cancel]; exact hρ
    have hsplit := Finset.add_sum_erase T
      (fun ρ' ↦ (analyticOrderNatAt (fShift χ t) ρ' : ℂ) / (z - ρ')) hmem
    have hrest : 0 ≤ (∑ ρ' ∈ T.erase (ρ - c),
        (analyticOrderNatAt (fShift χ t) ρ' : ℂ) / (z - ρ')).re := by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun ρ' h ↦ hterm ρ' (Finset.mem_of_mem_erase h)
    have hzr : z - (ρ - c) = ((1 + d - ρ.re : ℝ) : ℂ) := by
      rw [hρc]; simp only [z]; push_cast; ring
    have hone : 1 / (1 + d - ρ.re) ≤
        ((analyticOrderNatAt (fShift χ t) (ρ - c) : ℂ) / (z - (ρ - c))).re := by
      have h0 : fShift χ t (ρ - c) = 0 := by
        show DirichletCharacter.LFunction χ (ρ - c + c) = 0
        rw [sub_add_cancel]; exact hρ
      have h1 : (1 : ℝ) ≤ analyticOrderNatAt (fShift χ t) (ρ - c) := by
        exact_mod_cast one_le_order hχ t h0
      rw [hzr, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_le_div_of_nonneg_right h1 hpos.le
    rw [← hsplit, add_re] at hmain
    linarith
  · push Not at hin
    rw [hρc, Complex.norm_real, Real.norm_eq_abs] at hin
    have hβ' : ρ.re < 3 / 4 := by
      rcases lt_abs.mp hin with h | h <;> linarith
    have h4 : 1 / (1 + d - ρ.re) ≤ 4 := by
      rw [div_le_iff₀ hpos]; linarith [hd0.1]
    have hS : 0 ≤ (∑ ρ' ∈ T, (analyticOrderNatAt (fShift χ t) ρ' : ℂ) / (z - ρ')).re := by
      rw [Complex.re_sum]; exact Finset.sum_nonneg hterm
    linarith

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftOne_bound : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.shiftOne_bound_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.shiftOne_bound_hcsp_sol
