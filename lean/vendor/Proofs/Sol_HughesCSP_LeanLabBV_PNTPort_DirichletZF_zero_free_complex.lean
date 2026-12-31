/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.zero_free_complex`, Prove2Me theorem 602ad45f-1c9f-5737-bd2d-b8e38eafd292
  https://prove2.me/theorems/602ad45f-1c9f-5737-bd2d-b8e38eafd292
Submission 0518f9d4-579a-4f60-bdcb-c2a3f0cd42cc by vincentmele,
  submitted 2026-12-22 13:33 UTC, accepted 2026-12-22 13:34 UTC.
Statement by vincentmele, published 2026-12-22 13:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_zero_free_complex`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_principal_bound
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftAny_bound
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftOne_bound
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one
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

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

-- from LeanLabBV_PNTPort_DirichletZF_ZeroFree.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter

open scoped LSeries.notation

private lemma neg_div_re_eq (a b : ℂ) : (-a / b).re = -(a / b).re := by rw [neg_div, neg_re]

private lemma log_Bt_two_mul_le {N : ℕ} [NeZero N] (t : ℝ) :
    Real.log (Bt N (2 * t)) ≤ 2 * Real.log (Bt N t) := by
  have h1 := one_lt_Bt (N := N) t
  have hB2 : Bt N (2 * t) ≤ 2 * Bt N t := by
    unfold Bt
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hZ := Z_pos
    rw [abs_mul, abs_two]
    have : 2 * |t| + 3 ≤ 2 * (|t| + 3) := by linarith
    have hNZ : 0 ≤ 2 * (N : ℝ) * Z := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hNZ]
  have h6 : 2 ≤ Bt N t := by
    unfold Bt
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have hZ := one_le_Z
    have ht := abs_nonneg t
    have : (6 : ℝ) ≤ 2 * N * (|t| + 3) := by nlinarith
    nlinarith
  calc Real.log (Bt N (2 * t)) ≤ Real.log (2 * Bt N t) :=
        Real.log_le_log (by linarith [one_lt_Bt (N := N) (2 * t)]) hB2
    _ = Real.log 2 + Real.log (Bt N t) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ Real.log (Bt N t) + Real.log (Bt N t) := by
        gcongr
    _ = 2 * Real.log (Bt N t) := by ring

private lemma one_le_log_Bt {N : ℕ} [NeZero N] (t : ℝ) : 1 ≤ Real.log (Bt N t) := by
  have h6 : Real.exp 1 ≤ Bt N t := by
    unfold Bt
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have hZ := one_le_Z
    have ht := abs_nonneg t
    have : (6 : ℝ) ≤ 2 * N * (|t| + 3) := by nlinarith
    have he := Real.exp_one_lt_d9
    nlinarith
  rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
  exact h6

/-- The zero-free region for Dirichlet characters with `χ² ≠ 1`, uniform in the modulus. -/
private theorem zero_free_complex_hcsp_sol : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ ^ 2 ≠ 1 → ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
      ρ.re ≤ 1 - c / Real.log (Bt N ρ.im) := by
  obtain ⟨A, hA, hprin⟩ := principal_bound
  set M : ℝ := 6 * K0 + 3 * A + 16 with hM
  have hK := K0_pos
  have hMpos : 1 < M := by rw [hM]; linarith
  refine ⟨3 / (52 * M), by positivity, fun N _ χ hχ2 ρ hρ ↦ ?_⟩
  have hχ : χ ≠ 1 := by rintro rfl; exact hχ2 (one_pow 2)
  set t := ρ.im with ht
  set Lg := Real.log (Bt N t) with hLg
  have hL1 : 1 ≤ Lg := one_le_log_Bt t
  set D := M * Lg with hD
  have hD1 : 1 < D := by rw [hD]; nlinarith
  set d : ℝ := 1 / (4 * D) with hd
  have hd0 : d ∈ Ioo 0 1 := by
    rw [hd]; constructor
    · positivity
    · rw [div_lt_one (by linarith)]; linarith
  have hβ1 : ρ.re < 1 := by
    by_contra hc; push Not at hc
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ
  have hpos : 0 < 1 + d - ρ.re := by linarith [hd0.1]
  -- the three bounds
  have b0 := hprin N d hd0
  have b1 := shiftOne_bound hχ hd0 hρ
  have b2 := shiftAny_bound (by exact hχ2 : χ ^ 2 ≠ 1) (2 * t) hd0
  have hlog2 := log_Bt_two_mul_le (N := N) t
  have key := three_four_one χ (show 1 < 1 + d by linarith [hd0.1]) t
  simp only [Complex.ofReal_add, Complex.ofReal_one] at key
  have c1 : (1 : ℂ) + d + t * I = 1 + d + I * t := by ring
  have c2 : (1 : ℂ) + d + 2 * t * I = 1 + d + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
  rw [c1, c2] at key
  simp only [neg_div_re_eq] at key b0
  rw [← ht] at b1
  rw [← hLg] at b1 hlog2
  -- combine: `4/(1 + d - β) ≤ 3/d + M Lg`
  have hcomb : 4 / (1 + d - ρ.re) ≤ 3 / d + D := by
    have hKL : 0 ≤ K0 * Lg := mul_nonneg hK.le (by linarith)
    have e4 : 4 / (1 + d - ρ.re) = 4 * (1 / (1 + d - ρ.re)) := by ring
    have e3 : 3 / d = 3 * (1 / d) := by ring
    have hA' : A ≤ A * Lg := le_mul_of_one_le_right (by linarith) hL1
    have h2 := mul_le_mul_of_nonneg_left hlog2 hK.le
    rw [e4, e3, hD, hM]
    nlinarith
  have h3d : 3 / d = 12 * D := by rw [hd]; field_simp; ring
  rw [h3d] at hcomb
  have h13 : 4 ≤ 13 * D * (1 + d - ρ.re) := by
    rw [div_le_iff₀ hpos] at hcomb; linarith
  -- so `β ≤ 1 + d - 4/(13 D) = 1 - (3/52)/D`
  have hfinal : ρ.re ≤ 1 - 3 / (52 * D) := by
    have hDpos : 0 < D := by linarith
    have : 4 / (13 * D) ≤ 1 + d - ρ.re := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have e : 1 + d - 4 / (13 * D) = 1 - 3 / (52 * D) := by
      rw [hd]; field_simp; ring
    linarith
  have e : 3 / (52 * M) / Lg = 3 / (52 * D) := by
    rw [hD]; field_simp
  rw [e]; exact hfinal

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_zero_free_complex : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.zero_free_complex_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.zero_free_complex_hcsp_sol
