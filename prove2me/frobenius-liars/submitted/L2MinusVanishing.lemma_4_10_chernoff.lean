import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_p245h_chernoff_markov
import Theorems.Thm_L2MinusVanishing_p245h_chernoff_prod

open L2MinusVanishing

open Classical in
theorem solution :
    ∃ w₁ : ℝ, ∀ (Y w δ : ℝ), 5 ≤ Y → w₁ ≤ w → w ≤ Y → 0 < δ → δ < 1 →
      ∑ R ∈ (primesIcc5 Y).powerset, (if VR R < (1 - δ) * VR (primesIcc5 w) then rhoR Y R else 0) ≤
        Real.exp (1 - δ * w) := by
  obtain ⟨w₀, hw₀⟩ := p245h_chernoff_prod
  refine ⟨max w₀ 1, fun Y w δ hY hw hwY hδ0 hδ1 => ?_⟩
  have hw1 : 1 ≤ w := le_trans (le_max_right _ _) hw
  have hw0 : 0 < w := by linarith
  have hprod := hw₀ Y w (le_trans (le_max_left _ _) hw) hwY
  have hVpos : 0 < VR (primesIcc5 w) := by
    refine Finset.prod_pos (fun ℓ hℓ => ?_)
    have hm : 5 ≤ ℓ := by
      unfold primesIcc5 at hℓ
      rw [Finset.mem_filter, Finset.mem_Icc] at hℓ
      exact hℓ.1.1
    have : (5 : ℝ) ≤ ℓ := by exact_mod_cast hm
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hc : 0 < (1 - δ) * VR (primesIcc5 w) := mul_pos (by linarith) hVpos
  have hmark := p245h_chernoff_markov Y w _ hw0.le hc
  refine hmark.trans ?_
  have hcw : ((1 - δ) * VR (primesIcc5 w)) ^ w = (1 - δ) ^ w * VR (primesIcc5 w) ^ w :=
    Real.mul_rpow (by linarith) hVpos.le
  have hVV : VR (primesIcc5 w) ^ w * VR (primesIcc5 w) ^ (-w) = 1 := by
    rw [← Real.rpow_add hVpos]; simp
  have hlt : (1 - δ) ^ w ≤ Real.exp (-(δ * w)) := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    calc (1 - δ) ^ w ≤ Real.exp (-δ) ^ w := Real.rpow_le_rpow (by linarith) h1 hw0.le
      _ = Real.exp (-(δ * w)) := by rw [← Real.exp_mul]; ring_nf
  have hpowpos : 0 ≤ ((1 - δ) * VR (primesIcc5 w)) ^ w := Real.rpow_nonneg hc.le _
  calc ((1 - δ) * VR (primesIcc5 w)) ^ w *
        ∏ ℓ ∈ primesIcc5 Y, (1 + (((1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) - 1) / ℓ))
      ≤ ((1 - δ) * VR (primesIcc5 w)) ^ w * (Real.exp 1 * VR (primesIcc5 w) ^ (-w)) :=
        mul_le_mul_of_nonneg_left hprod hpowpos
    _ = (1 - δ) ^ w * Real.exp 1 * (VR (primesIcc5 w) ^ w * VR (primesIcc5 w) ^ (-w)) := by
        rw [hcw]; ring
    _ = (1 - δ) ^ w * Real.exp 1 := by rw [hVV, mul_one]
    _ ≤ Real.exp (-(δ * w)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le
    _ = Real.exp (1 - δ * w) := by rw [← Real.exp_add]; ring_nf
