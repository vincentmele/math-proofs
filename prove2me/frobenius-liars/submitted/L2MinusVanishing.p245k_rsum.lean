import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_10_chernoff

open L2MinusVanishing

namespace P245KRsum

lemma VR_nonneg (Y : ℝ) (R : Finset ℕ) (hR : R ⊆ primesIcc5 Y) : 0 ≤ VR R := by
  unfold VR
  apply Finset.prod_nonneg
  intro l hl
  have := hR hl
  unfold primesIcc5 at this
  rw [Finset.mem_filter, Finset.mem_Icc] at this
  have h5 : (5 : ℝ) ≤ l := by exact_mod_cast this.1.1
  have : 2 / ((l : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

lemma rho_nonneg (Y : ℝ) (R : Finset ℕ) : 0 ≤ rhoR Y R := by
  unfold rhoR
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun ℓ _ => by positivity)
  · apply Finset.prod_nonneg
    intro ℓ hℓ
    have hmem := (Finset.mem_sdiff.1 hℓ).1
    unfold primesIcc5 at hmem
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast hmem.1.1
    have : 1 / (ℓ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

lemma rho_sum (Y : ℝ) : ∑ R ∈ (primesIcc5 Y).powerset, rhoR Y R = 1 := by
  have h := Finset.prod_add (fun ℓ : ℕ => 1 / (ℓ : ℝ)) (fun ℓ : ℕ => 1 - 1 / (ℓ : ℝ)) (primesIcc5 Y)
  have h1 : ∏ ℓ ∈ primesIcc5 Y, (1 / (ℓ : ℝ) + (1 - 1 / (ℓ : ℝ))) = 1 := by
    apply Finset.prod_eq_one; intro ℓ _; ring
  rw [h1] at h
  exact h.symm

end P245KRsum

open P245KRsum in
open Classical in
theorem solution : ∃ w₁ : ℝ, ∀ (Y w δ c : ℝ), 5 ≤ Y → w₁ ≤ w → w ≤ Y → 0 < δ → δ < 1 → 0 ≤ c →
    ∑ R ∈ (primesIcc5 Y).powerset, rhoR Y R * Real.exp (-(1 / 2) * VR R * c) ≤
      Real.exp (-(1 / 2) * (1 - δ) * VR (primesIcc5 w) * c) + Real.exp (1 - δ * w) := by
  obtain ⟨w₁, hw₁⟩ := lemma_4_10_chernoff
  refine ⟨w₁, fun Y w δ c hY hw hwY hδ0 hδ1 hc => ?_⟩
  have hch := hw₁ Y w δ hY hw hwY hδ0 hδ1
  set E := Real.exp (-(1 / 2) * (1 - δ) * VR (primesIcc5 w) * c) with hE
  have hterm : ∀ R ∈ (primesIcc5 Y).powerset,
      rhoR Y R * Real.exp (-(1 / 2) * VR R * c) ≤
        (if VR R < (1 - δ) * VR (primesIcc5 w) then rhoR Y R else 0) + rhoR Y R * E := by
    intro R hR
    have hRs := Finset.mem_powerset.1 hR
    have hρ := rho_nonneg Y R
    have hV := VR_nonneg Y R hRs
    have hEpos : 0 ≤ E := (Real.exp_pos _).le
    by_cases hcase : VR R < (1 - δ) * VR (primesIcc5 w)
    · rw [if_pos hcase]
      have : Real.exp (-(1 / 2) * VR R * c) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_nonneg hV hc
        linarith
      calc rhoR Y R * Real.exp (-(1 / 2) * VR R * c) ≤ rhoR Y R * 1 := mul_le_mul_of_nonneg_left this hρ
        _ = rhoR Y R := mul_one _
        _ ≤ _ := by have := mul_nonneg hρ hEpos; linarith
    · rw [if_neg hcase, zero_add]
      have hcase := not_lt.1 hcase
      have : Real.exp (-(1 / 2) * VR R * c) ≤ E := by
        apply Real.exp_le_exp.2
        have : (1 - δ) * VR (primesIcc5 w) * c ≤ VR R * c := mul_le_mul_of_nonneg_right hcase hc
        nlinarith
      exact mul_le_mul_of_nonneg_left this hρ
  calc ∑ R ∈ (primesIcc5 Y).powerset, rhoR Y R * Real.exp (-(1 / 2) * VR R * c)
      ≤ ∑ R ∈ (primesIcc5 Y).powerset,
          ((if VR R < (1 - δ) * VR (primesIcc5 w) then rhoR Y R else 0) + rhoR Y R * E) :=
        Finset.sum_le_sum hterm
    _ = (∑ R ∈ (primesIcc5 Y).powerset, (if VR R < (1 - δ) * VR (primesIcc5 w) then rhoR Y R else 0)) +
          (∑ R ∈ (primesIcc5 Y).powerset, rhoR Y R) * E := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ Real.exp (1 - δ * w) + 1 * E := by
        rw [rho_sum]
        exact add_le_add hch le_rfl
    _ = E + Real.exp (1 - δ * w) := by ring
