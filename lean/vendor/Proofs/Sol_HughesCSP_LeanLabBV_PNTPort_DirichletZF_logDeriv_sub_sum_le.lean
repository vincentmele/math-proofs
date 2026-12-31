/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.logDeriv_sub_sum_le`, Prove2Me theorem b6f63d9c-4f60-5c0d-8288-761a41f5f60c
  https://prove2.me/theorems/b6f63d9c-4f60-5c0d-8288-761a41f5f60c
Submission 3169a41c-5368-4612-bed5-ddd427dcb6a8 by vincentmele,
  submitted 2026-12-22 13:33 UTC, accepted 2026-12-22 13:34 UTC.
Statement by vincentmele, published 2026-12-22 13:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_logDeriv_sub_sum_le`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_LFunction_disc
import Batteries.Tactic.Lemma
import Mathlib

set_option maxSynthPendingDepth 3

-- from LeanLabBV_PNTPort_DirichletZF_LogDeriv.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric

open scoped LSeries.notation ArithmeticFunction.Moebius

variable {N : ℕ} [NeZero N]

private lemma one_lt_Bt (t : ℝ) : 1 < Bt N t := by
  unfold Bt
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hZ := one_le_Z
  have ht := abs_nonneg t
  have h1 : (1 : ℝ) ≤ 2 * N * (|t| + 3) := by nlinarith
  nlinarith

/-- The Borel-Caratheodory bound for `L'/L` minus its nearby zeros. -/
private theorem logDeriv_sub_sum_le_hcsp_sol {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (2 / 3) \ SetOfZeros (4 / 5) (fShift χ t)) :
    ‖deriv (fShift χ t) z / fShift χ t z -
      ∑ ρ ∈ (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1)
        (fShift_finite_zeros hχ t)).toFinset,
        analyticOrderNatAt (fShift χ t) ρ / (z - ρ)‖ ≤ K0 * Real.log (Bt N t) := by
  set f := fShift χ t with hf
  have f0 : f 0 ≠ 0 := fShift_zero_ne χ t
  have hfz : f z ≠ 0 := by
    intro h
    exact hz.2 ⟨(mem_closedBall_zero_iff.mp hz.1).trans (by norm_num), h⟩
  set g : ℂ → ℂ := fun z ↦ f z / f 0 with hg
  have gAnalytic : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) :=
    fun z _ ↦ (fShift_analyticAt hχ t z).div_const
  have g0 : g 0 = 1 := by simp [hg, f0]
  have hzeros : ∀ R, SetOfZeros R g = SetOfZeros R f := by
    intro R; ext ρ; simp [SetOfZeros, hg, f0]
  have gFinite : (SetOfZeros 1 g).Finite := by
    rw [hzeros]; exact fShift_finite_zeros hχ t
  have gBound : ∀ w : ℂ, ‖w‖ ≤ 5 / 6 → ‖g w‖ ≤ Bt N t := by
    intro w hw
    have h1 := norm_LFunction_disc hχ t hw
    have h2 := norm_LFunction_ge χ t
    have hf0 : ‖f 0‖ = ‖DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t)‖ := by
      simp [hf, fShift]
    have hpos : 0 < ‖f 0‖ := norm_pos_iff.mpr f0
    rw [hg, norm_div, div_le_iff₀ hpos]
    have hZ := Z_pos
    have : 1 ≤ Z * ‖f 0‖ := by
      rw [hf0]; rw [div_le_iff₀ hZ] at h2; linarith
    unfold Bt
    have hb : 0 ≤ 2 * (N : ℝ) * (|t| + 3) := by positivity
    calc ‖f w‖ ≤ 2 * N * (|t| + 3) := h1
      _ ≤ 2 * N * (|t| + 3) * (Z * ‖f 0‖) := le_mul_of_one_le_right hb this
      _ = 2 * N * (|t| + 3) * Z * ‖f 0‖ := by ring
  have ghz : z ∈ closedBall (0 : ℂ) (2 / 3) \ SetOfZeros (4 / 5) g := by
    rw [hzeros]; exact hz
  have key := FinalBound (one_lt_Bt t) (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    (by norm_num : (3 / 4 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) < 5 / 6)
    (by norm_num : (5 / 6 : ℝ) < 1) gAnalytic g0 gFinite gBound ghz
  have hset : (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1) gFinite).toFinset =
      (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1)
        (fShift_finite_zeros hχ t)).toFinset := by
    simp only [Set.Finite.toFinset_inj]; exact hzeros _
  rw [hset] at key
  have hderiv : deriv g z / g z = deriv f z / f z := by
    have : deriv g z = deriv f z / f 0 := by
      simp only [hg]; rw [deriv_div_const]
    rw [this]; simp only [hg]; field_simp
  have hord : ∀ ρ, analyticOrderNatAt g ρ = analyticOrderNatAt f ρ := fun ρ ↦
    analyticOrderNatAt_fun_div_const f0 (fShift_analyticAt hχ t ρ)
  simp only [hderiv, hord] at key
  convert key using 2
  rfl

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_logDeriv_sub_sum_le : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.logDeriv_sub_sum_le_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.logDeriv_sub_sum_le_hcsp_sol
