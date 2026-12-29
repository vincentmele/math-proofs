import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_hr_eq_3_2
import Theorems.Thm_L2MinusVanishing_p245h_rankin_split
import Theorems.Thm_L2MinusVanishing_p245h_rankin_ratio

open L2MinusVanishing

open Classical in
theorem solution :
    ∃ y₀ : ℝ, ∀ (P : Set ℕ) (y : ℝ), (∀ p ∈ P, p.Prime) → y₀ ≤ y →
      (1 / 2 : ℝ) * ∏ p ∈ (Finset.Icc 1 ⌊y ^ (1 / 6 : ℝ)⌋₊).filter (fun p : ℕ => p ∈ P), (1 - 1 / (p : ℝ))⁻¹ ≤
        ∑ m ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m ∈ genBy P), (1 : ℝ) / m := by
  refine ⟨Real.exp 120, fun P y hP hy => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hlogy : 120 ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos _) hy
    rwa [Real.log_exp] at this
  set v := y ^ (1 / 6 : ℝ) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hy0 _
  have hlogv : Real.log v = Real.log y / 6 := by
    rw [hv, Real.log_rpow hy0]; ring
  have hlogv20 : 20 ≤ Real.log v := by rw [hlogv]; linarith
  set σ := 1 / Real.log v with hσ
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ < 1 := by
    rw [hσ, div_lt_one (by linarith)]; linarith
  have hσlv : σ * Real.log v = 1 := by rw [hσ]; field_simp
  have hσ20 : σ ≤ 1 / 20 := by
    rw [hσ]; exact one_div_le_one_div_of_le (by norm_num) hlogv20
  have hlog5 : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  have hσ5 : σ * Real.log 5 ≤ 1 / 10 := by nlinarith
  set s := (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ P) with hs
  have hsP : ∀ p ∈ s, p.Prime := fun p hp => hP p (Finset.mem_filter.1 hp).2
  have hsv : ∀ p ∈ s, (p : ℝ) ≤ v := by
    intro p hp
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2
    exact (Nat.le_floor_iff hv0.le).1 this
  obtain ⟨hsplit, -⟩ := p245h_rankin_split s hsP σ y hσ0 hσ1 hy0
  have hratio := p245h_rankin_ratio s hsP v σ hsv hσ0 hσlv.le hσ5
  -- the sum of log p / p over s
  have hsum : ∑ p ∈ s, Real.log p / p ≤ Real.log v + 1 := by
    have h32 := hr_eq_3_2 2 v (by norm_num) (by linarith [hlogv20, Real.add_one_le_exp (Real.log v), Real.exp_log hv0])
    have hsub : s ⊆ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) ≤ (p : ℝ)) := by
      intro p hp
      have hp' := hsP p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp', by exact_mod_cast hp'.two_le⟩
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    have hl2 : Real.log (v / 2) ≤ Real.log v := Real.log_le_log (by positivity) (by linarith)
    linarith
  set H := ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ with hH
  set K := ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹ with hK
  have hHpos : 0 < H := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hsP p hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_pos.2 (by linarith)
  have hexpo : 4 * σ * ∑ p ∈ s, Real.log p / p ≤ 4.2 := by
    have h1 : 4 * σ * ∑ p ∈ s, Real.log p / p ≤ 4 * σ * (Real.log v + 1) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    nlinarith
  have hKH : K ≤ Real.exp 4.2 * H :=
    hratio.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexpo) hHpos.le)
  have hyσ : y ^ (-σ) = Real.exp (-6) := by
    rw [Real.rpow_def_of_pos hy0]
    congr 1
    have : Real.log y = 6 * Real.log v := by rw [hlogv]; ring
    rw [this]; nlinarith
  have hcoef : Real.exp (-6) * Real.exp 4.2 ≤ 1 / 2 := by
    rw [← Real.exp_add]
    have h1 := Real.add_one_le_exp (1.8 : ℝ)
    have h2 : Real.exp (-6 + 4.2) * Real.exp 1.8 = 1 := by rw [← Real.exp_add]; norm_num
    have h3 : 0 < Real.exp (-6 + 4.2) := Real.exp_pos _
    nlinarith
  have hS0 : H ≤ ∑ m ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m.primeFactors ⊆ s), (1 : ℝ) / m +
      Real.exp (-6) * K := by rw [← hyσ]; exact hsplit
  have hmain : Real.exp (-6) * K ≤ (1 / 2) * H := by
    calc Real.exp (-6) * K ≤ Real.exp (-6) * (Real.exp 4.2 * H) :=
          mul_le_mul_of_nonneg_left hKH (Real.exp_pos _).le
      _ = (Real.exp (-6) * Real.exp 4.2) * H := by ring
      _ ≤ (1 / 2) * H := mul_le_mul_of_nonneg_right hcoef hHpos.le
  have hsub2 : ∑ m ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m.primeFactors ⊆ s), (1 : ℝ) / m ≤
      ∑ m ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m ∈ genBy P), (1 : ℝ) / m := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
      (fun m _ _ => by positivity)
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, ?_, fun p hp => ?_⟩
    · exact (Finset.mem_Icc.1 hm.1).1
    · exact (Finset.mem_filter.1 (hm.2 hp)).2
  linarith

