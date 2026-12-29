/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245h_chernoff_markov`, Prove2Me theorem 0a7e7149-27a1-596c-9cc4-6689fc25d5a1
  https://prove2.me/theorems/0a7e7149-27a1-596c-9cc4-6689fc25d5a1
Submission 85d3113c-c81f-4cc3-adcb-949f33cd158e by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC.
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245h_chernoff_markov`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

private lemma chm_mem {Y : ℝ} {ℓ : ℕ} (h : ℓ ∈ primesIcc5 Y) : ℓ.Prime ∧ 5 ≤ ℓ := by
  unfold primesIcc5 at h
  rw [Finset.mem_filter, Finset.mem_Icc] at h
  exact ⟨h.2, h.1.1⟩

private lemma chm_factor_pos {ℓ : ℕ} (h : 5 ≤ ℓ) : 0 < 1 - 2 / ((ℓ : ℝ) - 1) := by
  have : (5 : ℝ) ≤ ℓ := by exact_mod_cast h
  rw [sub_pos, div_lt_one (by linarith)]; linarith

private lemma chm_VR_pos {R : Finset ℕ} (h : ∀ ℓ ∈ R, 5 ≤ ℓ) : 0 < VR R :=
  Finset.prod_pos (fun ℓ hℓ => chm_factor_pos (h ℓ hℓ))

private lemma chm_rho_nonneg {Y : ℝ} {R : Finset ℕ} : 0 ≤ rhoR Y R := by
  unfold rhoR
  refine mul_nonneg (Finset.prod_nonneg (fun ℓ hℓ => by positivity)) (Finset.prod_nonneg ?_)
  intro ℓ hℓ
  have h := chm_mem (Finset.mem_sdiff.1 hℓ).1
  have : (5 : ℝ) ≤ ℓ := by exact_mod_cast h.2
  have : 1 / (ℓ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

end L2MinusVanishing

open L2MinusVanishing

open Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245h_chernoff_markov (Y w c : ℝ) (hw : 0 ≤ w) (hc : 0 < c) :
    ∑ R ∈ (primesIcc5 Y).powerset, (if VR R < c then rhoR Y R else 0) ≤
      c ^ w * ∏ ℓ ∈ primesIcc5 Y, (1 + (((1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) - 1) / ℓ)) := by
  set T := primesIcc5 Y with hT
  set x : ℕ → ℝ := fun ℓ => (1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) with hx
  have hmemT : ∀ ℓ ∈ T, 5 ≤ ℓ := fun ℓ h => (chm_mem h).2
  -- Step 1: Markov
  have step1 : ∀ R ∈ T.powerset, (if VR R < c then rhoR Y R else 0) ≤
      c ^ w * ((∏ ℓ ∈ R, (1 / (ℓ : ℝ) * x ℓ)) * ∏ ℓ ∈ T \ R, (1 - 1 / (ℓ : ℝ))) := by
    intro R hR
    have hRT : R ⊆ T := Finset.mem_powerset.1 hR
    have hVR : 0 < VR R := chm_VR_pos (fun ℓ hℓ => hmemT ℓ (hRT hℓ))
    have hid : rhoR Y R * VR R ^ (-w) =
        (∏ ℓ ∈ R, (1 / (ℓ : ℝ) * x ℓ)) * ∏ ℓ ∈ T \ R, (1 - 1 / (ℓ : ℝ)) := by
      have h1 : VR R ^ (-w) = ∏ ℓ ∈ R, x ℓ := by
        unfold VR
        rw [Real.finsetProd_rpow]
        intro ℓ hℓ
        exact (chm_factor_pos (hmemT ℓ (hRT hℓ))).le
      rw [h1, Finset.prod_mul_distrib]
      unfold rhoR
      ring
    have hrho := chm_rho_nonneg (Y := Y) (R := R)
    rw [← hid]
    have hVw : 0 < VR R ^ (-w) := Real.rpow_pos_of_pos hVR _
    by_cases hlt : VR R < c
    · rw [if_pos hlt]
      have h1 : 1 ≤ c ^ w * VR R ^ (-w) := by
        have : VR R ^ w ≤ c ^ w := Real.rpow_le_rpow hVR.le hlt.le hw
        have hVw' : 0 < VR R ^ w := Real.rpow_pos_of_pos hVR _
        rw [Real.rpow_neg hVR.le, ← div_eq_mul_inv, one_le_div hVw']
        exact this
      nlinarith [mul_nonneg hrho (sub_nonneg.2 h1)]
    · rw [if_neg hlt]
      exact mul_nonneg (Real.rpow_nonneg hc.le _) (mul_nonneg hrho hVw.le)
  refine le_trans (Finset.sum_le_sum step1) ?_
  rw [← Finset.mul_sum]
  refine le_of_eq ?_
  congr 1
  have := Finset.prod_add (fun ℓ : ℕ => 1 / (ℓ : ℝ) * x ℓ) (fun ℓ : ℕ => 1 - 1 / (ℓ : ℝ)) T
  rw [← this]
  refine Finset.prod_congr rfl (fun ℓ hℓ => ?_)
  have : (ℓ : ℝ) ≠ 0 := by
    have : (5 : ℝ) ≤ ℓ := by exact_mod_cast hmemT ℓ hℓ
    linarith
  simp only [hx]
  field_simp
  ring
