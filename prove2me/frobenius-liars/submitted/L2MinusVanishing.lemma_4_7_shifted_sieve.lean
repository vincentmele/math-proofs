import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_4_2_fundamental_lemma
import Theorems.Thm_L2MinusVanishing_p245e_li_facts
import Theorems.Thm_L2MinusVanishing_p245e_shifted_omega2
import Theorems.Thm_L2MinusVanishing_p245e_shifted_setup
import Theorems.Thm_L2MinusVanishing_p245e_shifted_r0
import Theorems.Thm_L2MinusVanishing_p245e_shifted_r1

open L2MinusVanishing

theorem solution :
    ∃ t₁ C : ℝ, ∀ t : ℝ, t₁ ≤ t → ∀ z : ℝ, 5 < z → z ≤ li t / 2 →
      |(Ssifted t z : ℝ) - li t / 2 * Vprod z| ≤
        C * (li t / 2 * Vprod z) *
          (Real.exp (-(Real.log (li t / 2) / Real.log z) / 2 *
              (Real.log (Real.log (li t / 2) / Real.log z) -
                Real.log (Real.log (3 * (Real.log (li t / 2) / Real.log z))) - Real.log 4 - 2)) +
            1 / Real.log t) := by
  obtain ⟨t₂a, ht₂a, hf⟩ := L2MinusVanishing.p245e_li_facts
  obtain ⟨A₂, hA₂, hΩ2⟩ := L2MinusVanishing.p245e_shifted_omega2
  obtain ⟨hV, hΩ1, hS, hW⟩ := L2MinusVanishing.p245e_shifted_setup
  obtain ⟨t₂b, ht₂b, hr0⟩ := L2MinusVanishing.p245e_shifted_r0
  obtain ⟨t₂c, ht₂c, hr1⟩ := L2MinusVanishing.p245e_shifted_r1
  have key : ∀ U' : ℝ, ∃ C₀ K : ℝ, 1 ≤ U' → 0 < C₀ ∧ ∀ t : ℝ, t₂c ≤ t →
      CondR1 (shiftedSeq t) {p : ℕ | 5 ≤ p} omegaShifted (li t / 2) 2 (1 / 2) U' C₀ K := by
    intro U'
    by_cases h : 1 ≤ U'
    · obtain ⟨C₀, K, h1, h2⟩ := hr1 U' h
      exact ⟨C₀, K, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, 0, fun h' => absurd h' h⟩
  choose C₀ K hCK using key
  obtain ⟨C, hC⟩ := L2MinusVanishing.lemma_4_2_fundamental_lemma 2 (1 / 2) 2 A₂ (5 / 2) 1 C₀ K
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA₂ (by norm_num) le_rfl
  refine ⟨max (max t₂a t₂b) t₂c, 6 * max C 0, ?_⟩
  intro t ht z hz5 hzX
  have ht2a : t₂a ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht2b : t₂b ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht2c : t₂c ≤ t := le_trans (le_max_right _ _) ht
  have ht2 : 2 ≤ t := le_trans ht₂a ht2a
  obtain ⟨hX1, hXt, hhalf, h8, h4⟩ := hf t ht2a
  set X := li t / 2 with hX
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hX1' : 1 < X := by
    by_contra h
    push_neg at h
    have : X ≤ 1 := h
    have hXpos : 0 < X := by
      by_contra h'
      push_neg at h'
      have : X * Real.log t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h' hlt.le
      linarith
    have : Real.log X ≤ 0 := Real.log_nonpos hXpos.le h
    linarith
  have hz2 : 2 ≤ z := by linarith
  have hconc := hC (shiftedSeq t) {p : ℕ | 5 ≤ p} omegaShifted X 3 hX1' (by norm_num) hV hΩ1 hΩ2
    (hr0 t ht2b) (fun U' hU' => ⟨(hCK U' hU').1, (hCK U' hU').2 t ht2c⟩) z hz2 hzX
  rw [hS t z, hW z] at hconc
  set u := Real.log X / Real.log z with hu
  set E := Real.exp (-(1 / 2) * (Real.log X / Real.log z) *
      (Real.log (Real.log X / Real.log z) - Real.log (Real.log (3 * (Real.log X / Real.log z))) -
        Real.log (2 / (1 / 2)) - 2)) with hE
  have hE' : E = Real.exp (-(Real.log X / Real.log z) / 2 *
      (Real.log (Real.log X / Real.log z) - Real.log (Real.log (3 * (Real.log X / Real.log z))) -
        Real.log 4 - 2)) := by
    rw [hE, show (2 : ℝ) / (1 / 2) = 4 by norm_num]
    congr 1
    ring
  have hLX : 0 < Real.log X := by linarith
  have hnegU : Real.log X ^ (-(1 : ℝ)) ≤ 2 * (1 / Real.log t) := by
    rw [Real.rpow_neg_one, inv_eq_one_div, div_le_iff₀ hLX]
    have : 2 * (1 / Real.log t) * Real.log X = 2 * Real.log X / Real.log t := by ring
    rw [this, le_div_iff₀ hlt]
    linarith
  have hVpos : 0 ≤ Vprod z := by
    unfold Vprod
    apply Finset.prod_nonneg
    intro ℓ hℓ
    have h5 := (Finset.mem_filter.1 hℓ).2.2.1
    have hl : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5
    have : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have : 2 / ((ℓ : ℝ) - 1) ≤ 1 := by rw [div_le_one this]; linarith
    linarith
  have hP : 0 ≤ X * Vprod z := mul_nonneg (by linarith) hVpos
  set P := X * Vprod z with hPdef
  set r := 1 / Real.log t with hr
  have hr0 : 0 ≤ r := by positivity
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have hcC : C ≤ max C 0 := le_max_left _ _
  have hq : 0 ≤ Real.log X ^ (-(1 : ℝ)) := by positivity
  have hfinal : |(Ssifted t z : ℝ) - P| ≤ C * P * (E + 3 * Real.log X ^ (-(1 : ℝ))) := hconc
  rw [hE'] at hfinal
  rw [hE'] at hE0
  set E' := Real.exp (-(Real.log X / Real.log z) / 2 *
      (Real.log (Real.log X / Real.log z) - Real.log (Real.log (3 * (Real.log X / Real.log z))) -
        Real.log 4 - 2)) with hE'def
  calc |(Ssifted t z : ℝ) - P| ≤ C * P * (E' + 3 * Real.log X ^ (-(1 : ℝ))) := hfinal
    _ ≤ max C 0 * P * (E' + 3 * Real.log X ^ (-(1 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hcC hP
    _ ≤ max C 0 * P * (E' + 6 * r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := hnegU
        linarith
    _ ≤ 6 * max C 0 * P * (E' + r) := by
        have h1 : 0 ≤ max C 0 * P := mul_nonneg hc0 hP
        have : E' + 6 * r ≤ 6 * (E' + r) := by linarith
        calc max C 0 * P * (E' + 6 * r) ≤ max C 0 * P * (6 * (E' + r)) :=
              mul_le_mul_of_nonneg_left this h1
          _ = 6 * max C 0 * P * (E' + r) := by ring
