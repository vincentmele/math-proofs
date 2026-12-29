import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_cor_5_4_lower_half
import Theorems.Thm_L2MinusVanishing_thm_1_3_ii_upper_half
import Theorems.Thm_L2MinusVanishing_kappa0_bounds

/-!
Goal 2 from the lower half (Corollary 5.4), the upper half (Section 6) and `0 < kappa0` (`kappa0_bounds`).
The composition is the kit's `compose` (RT-245v2-fidelity C4), abstracted over `V` and `kappa`.
-/

open L2MinusVanishing

namespace P245NGoal2

theorem compose (V : ℝ → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hlow : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      0 < V x ∧ Real.log (x / V x) ≤
        (κ / 2 + ε) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2))
    (hup : ∀ δ : ℝ, 0 < δ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      V x ≤ x * Real.exp (-(1 - 2 * δ) * (κ / 2) *
        (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x * Real.exp (-(κ / 2 + ε) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) ≤ V x ∧
        V x ≤ x * Real.exp (-(κ / 2 - ε) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) := by
  obtain ⟨x₁, h₁⟩ := hlow ε hε
  obtain ⟨x₂, h₂⟩ := hup (ε / κ) (div_pos hε hκ)
  refine ⟨max (max x₁ x₂) 1, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hx)
  obtain ⟨hV, hlog⟩ := h₁ x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
  have hu := h₂ x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  set G := Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2 with hG
  constructor
  · rw [Real.log_le_iff_le_exp (div_pos hx0 hV), div_le_iff₀ hV] at hlog
    have hE : 0 < Real.exp ((κ / 2 + ε) * G) := Real.exp_pos _
    calc x * Real.exp (-(κ / 2 + ε) * G) = x * (Real.exp ((κ / 2 + ε) * G))⁻¹ := by
          rw [neg_mul, Real.exp_neg]
      _ ≤ (Real.exp ((κ / 2 + ε) * G) * V x) * (Real.exp ((κ / 2 + ε) * G))⁻¹ :=
          mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hE.le)
      _ = V x := by field_simp
  · have hk : -(1 - 2 * (ε / κ)) * (κ / 2) = -(κ / 2 - ε) := by
      field_simp
    rw [hk] at hu
    exact hu

end P245NGoal2

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x * Real.exp (-(kappa0 / 2 + ε) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) ≤ (V1count x : ℝ) ∧
        (V1count x : ℝ) ≤ x * Real.exp (-(kappa0 / 2 - ε) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) :=
  P245NGoal2.compose (fun x => (V1count x : ℝ)) kappa0 (lt_trans (by norm_num) kappa0_bounds.1)
    cor_5_4_lower_half thm_1_3_ii_upper_half ε hε
