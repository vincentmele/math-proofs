/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.shiftAny_bound`, Prove2Me theorem bf7d7e52-6aad-51fe-a258-31f751a5c332
  https://prove2.me/theorems/bf7d7e52-6aad-51fe-a258-31f751a5c332
Submission 6680d5bb-4a10-44b1-b935-dc1e9d35fb45 by vincentmele,
  submitted 2026-12-22 13:33 UTC, accepted 2026-12-22 13:34 UTC.
Statement by vincentmele, published 2026-12-22 13:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftAny_bound`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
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

private lemma re_natCast_div_nonneg (n : ℕ) {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ ((n : ℂ) / w).re := by
  rw [Complex.div_re]
  simp only [natCast_re, natCast_im, zero_mul, add_zero, zero_div]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) hw) (normSq_nonneg w)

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

/-- With no zero in hand: `-Re L'/L(1 + d + it, χ) ≤ K₀ log B(t)`. -/
private theorem shiftAny_bound_hcsp_sol {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {d : ℝ}
    (hd0 : d ∈ Ioo 0 1) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) /
        DirichletCharacter.LFunction χ (1 + d + I * t)).re ≤ K0 * Real.log (Bt N t) := by
  obtain ⟨hz, he⟩ := shift_setup hχ t hd0
  have key := logDeriv_sub_sum_le hχ t hz
  set z : ℂ := (d : ℂ) - 1 / 2
  set T := (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1)
    (fShift_finite_zeros hχ t)).toFinset
  have hd : deriv (fShift χ t) z = deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) := by
    show deriv (fun w ↦ DirichletCharacter.LFunction χ (w + ((3 : ℂ) / 2 + I * t))) z = _
    rw [deriv_comp_add_const, he]
  have hv : fShift χ t z = DirichletCharacter.LFunction χ (1 + d + I * t) := by
    show DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t)) = _
    rw [he]
  rw [hd, hv] at key
  have hS : 0 ≤ (∑ ρ ∈ T, (analyticOrderNatAt (fShift χ t) ρ : ℂ) / (z - ρ)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun ρ hρ ↦ re_natCast_div_nonneg _ ?_
    have hρ' := (Set.Finite.mem_toFinset _).mp hρ
    have hL : ρ + ((3 : ℂ) / 2 + I * t) ∈ {s : ℂ | s.re < 1} := by
      by_contra hc
      simp only [mem_ofPred_eq, not_lt] at hc
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ'.2
    simp only [mem_ofPred_eq] at hL
    rw [add_re, re_c] at hL
    simp [z]; linarith [hd0.1]
  have := (Complex.re_le_norm _).trans
    ((norm_neg (_ : ℂ)).le.trans key)
  rw [neg_sub, sub_re] at this
  linarith

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftAny_bound : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.shiftAny_bound_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.shiftAny_bound_hcsp_sol
