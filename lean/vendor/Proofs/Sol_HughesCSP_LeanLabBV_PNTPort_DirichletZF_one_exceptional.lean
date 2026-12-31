/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.one_exceptional`, Prove2Me theorem bac35582-3aba-5aa7-80d6-9a278cb316b2
  https://prove2.me/theorems/bac35582-3aba-5aa7-80d6-9a278cb316b2
Submission ea6de4e3-20f7-4b30-851a-f9fa6a296b04 by vincentmele,
  submitted 2026-12-22 13:35 UTC, accepted 2026-12-22 13:36 UTC.
Statement by vincentmele, published 2026-12-22 13:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 13:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_one_exceptional`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_ZeroFreeReal
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_box_zero_bound
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_four_nonneg
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftAny_bound
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_zero_free_complex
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

private lemma neg_div_re_eq (a b : ℂ) : (-a / b).re = -(a / b).re := by rw [neg_div, neg_re]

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

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

-- from LeanLabBV_PNTPort_DirichletZF_Exceptional.lean
namespace HughesCSP

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

private lemma log_Bt_le_two_log_Bt_zero {t : ℝ} (ht : |t| ≤ 1) :
    Real.log (Bt N t) ≤ 2 * Real.log (Bt N 0) := by
  have h0 := one_le_log_Bt (N := N) 0
  have hB : Bt N t ≤ 2 * Bt N 0 := by
    unfold Bt
    have hZ := Z_pos
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    simp only [abs_zero, zero_add]
    have : 2 * (N : ℝ) * (|t| + 3) ≤ 2 * (2 * N * 3) := by nlinarith
    nlinarith
  have h2 : Real.log 2 ≤ Real.log (Bt N 0) := by
    have := one_lt_Bt (N := N) 0
    have h6 : (2 : ℝ) ≤ Bt N 0 := by
      unfold Bt
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
      have hZ := one_le_Z
      simp only [abs_zero, zero_add]; nlinarith
    exact Real.log_le_log (by norm_num) h6
  calc Real.log (Bt N t) ≤ Real.log (2 * Bt N 0) :=
        Real.log_le_log (by linarith [one_lt_Bt (N := N) t]) hB
    _ = Real.log 2 + Real.log (Bt N 0) := Real.log_mul (by norm_num)
          (by linarith [one_lt_Bt (N := N) 0])
    _ ≤ 2 * Real.log (Bt N 0) := by linarith

private lemma neg_logDeriv_re_eq_LSeries {χ : DirichletCharacter ℂ N} {σ : ℝ} (hσ : 1 < σ) :
    -(deriv (DirichletCharacter.LFunction χ) (σ : ℂ) /
      DirichletCharacter.LFunction χ (σ : ℂ)).re =
      (LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) σ).re := by
  rw [← neg_logDeriv_eq_LSeries χ (by simpa using hσ), neg_div_re_eq]

/-- At most one non-principal character mod `N` has a zero in the box. -/
private theorem one_exceptional_hcsp_sol : ∃ c₅ : ℝ, 0 < c₅ ∧ c₅ ≤ 1 / 31 ∧ ∀ (N : ℕ) [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N), χ₁ ≠ 1 → χ₂ ≠ 1 → ∀ ρ₁ ρ₂ : ℂ,
      DirichletCharacter.LFunction χ₁ ρ₁ = 0 → DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
      1 - c₅ / Real.log (Bt N 0) ≤ ρ₁.re → |ρ₁.im| ≤ c₅ / Real.log (Bt N 0) →
      1 - c₅ / Real.log (Bt N 0) ≤ ρ₂.re → |ρ₂.im| ≤ c₅ / Real.log (Bt N 0) → χ₁ = χ₂ := by
  obtain ⟨C, hC, hz⟩ := ShiftZeroBound
  obtain ⟨c1, hc1, hcx⟩ := zero_free_complex
  have hK := K0_pos
  set c₅ : ℝ := min (1 / (31 * (3 * K0 + C + 1))) (c1 / 3) with hc5
  have hc5pos : 0 < c₅ := lt_min (by positivity) (by positivity)
  have hc531 : c₅ ≤ 1 / 31 := by
    refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨c₅, hc5pos, hc531, fun N _ χ₁ χ₂ h1 h2 ρ₁ ρ₂ hz1 hz2 hb1 hg1 hb2 hg2 ↦ ?_⟩
  set Lg := Real.log (Bt N 0) with hLg
  have hL1 : 1 ≤ Lg := one_le_log_Bt 0
  set η := c₅ / Lg with hη
  have hη0 : 0 < η := by positivity
  have hη31 : η ≤ 1 / 31 := by
    rw [hη, div_le_iff₀ (by linarith)]; nlinarith
  have hη1 : η ≤ 1 := by linarith
  -- a complex character has no zero in the box
  have noComplex : ∀ χ : DirichletCharacter ℂ N, ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
      1 - η ≤ ρ.re → |ρ.im| ≤ η → χ ^ 2 = 1 := by
    intro χ ρ hρ hb hg
    by_contra hsq
    have h := hcx N χ hsq ρ hρ
    have hle := log_Bt_le_two_log_Bt_zero (N := N) (hg.trans hη1)
    have hpos : 0 < Real.log (Bt N ρ.im) := by linarith [one_le_log_Bt (N := N) ρ.im]
    have : c1 / (2 * Lg) ≤ c1 / Real.log (Bt N ρ.im) :=
      div_le_div_of_nonneg_left hc1.le hpos hle
    have h3 : c₅ ≤ c1 / 3 := min_le_right _ _
    have : η < c1 / (2 * Lg) := by
      rw [hη, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith
  have hr1 := noComplex χ₁ ρ₁ hz1 hb1 hg1
  have hr2 := noComplex χ₂ ρ₂ hz2 hb2 hg2
  by_contra hne
  have h12 : χ₁ * χ₂ ≠ 1 := by
    intro h
    apply hne
    have : χ₂ = χ₂⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_two, hr2]
    rw [this, eq_inv_iff_mul_eq_one, h]
  set d := 2 * η with hd
  have hd0 : d ∈ Ioo 0 1 := ⟨by positivity, by linarith⟩
  have b0 := hz d hd0
  have B1 := box_zero_bound h1 hη0 hη31 hz1 hb1 hg1
  have B2 := box_zero_bound h2 hη0 hη31 hz2 hb2 hg2
  have B3 := shiftAny_bound h12 0 hd0
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at B3
  have hpos := four_nonneg hr1 hr2 (show 1 < 1 + d by linarith [hd0.1])
  have hs : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd0.1]
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    ← neg_logDeriv_re_eq_LSeries (show 1 < 1 + d by linarith [hd0.1]),
    ← neg_logDeriv_re_eq_LSeries (show 1 < 1 + d by linarith [hd0.1]),
    ← neg_logDeriv_re_eq_LSeries (show 1 < 1 + d by linarith [hd0.1])] at hpos
  have hcast : ((1 + d : ℝ) : ℂ) = 1 + d := by push_cast; ring
  rw [hcast, neg_div_re_eq] at hpos
  have hcast2 : (1 : ℂ) + 2 * (η : ℂ) = 1 + (d : ℂ) := by rw [hd]; push_cast; ring
  rw [hcast2] at B1 B2
  rw [← hLg] at B1 B2 B3
  -- `8/(15η) ≤ 1/d + C + 3 K₀ Lg`, impossible for small `c₅`
  have h8 : 8 / (15 * η) = 2 * (4 / (15 * η)) := by ring
  have hmain : 8 / (15 * η) ≤ 1 / d + C + 3 * K0 * Lg := by rw [h8]; linarith
  have e1 : 8 / (15 * η) - 1 / d = Lg / (30 * c₅) := by
    rw [hd, hη]; field_simp; ring
  have h5 : c₅ ≤ 1 / (31 * (3 * K0 + C + 1)) := min_le_left _ _
  have e2 : 31 * (3 * K0 + C + 1) * Lg / 30 ≤ Lg / (30 * c₅) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h5
    nlinarith
  nlinarith

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_one_exceptional : type_of% @HughesCSP.LeanLabBV.PNTPort.DirichletZF.one_exceptional_hcsp_sol := @HughesCSP.LeanLabBV.PNTPort.DirichletZF.one_exceptional_hcsp_sol
