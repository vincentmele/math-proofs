import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_hr_eq_3_2
import Theorems.Thm_L2MinusVanishing_p245h_rankin_split
import Theorems.Thm_L2MinusVanishing_p245h_rankin_ratio
import Theorems.Thm_ArtinPrimitiveRoots_mertens_product

open L2MinusVanishing Filter Topology

/-- Mertens: eventually `∏_{p ≤ z} (1 - 1/p)⁻¹ ≤ 2 log z`. -/
lemma rankin_up_mertens : ∃ z₁ : ℝ, ∀ z : ℝ, z₁ ≤ z →
    ∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤ 2 * Real.log z := by
  have hlim := ArtinPrimitiveRoots.mertens_product
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hhalf : (1 / 2 : ℝ) < Real.exp (-Real.eulerMascheroniConstant) := by
    have h1 : Real.exp (2 / 3) < 2 := by
      have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 2 < 8 := by
        have := Real.exp_one_lt_d9
        have h2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h2']; nlinarith [Real.exp_pos 1]
      by_contra hcon
      push Not at hcon
      have : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hcon 3
      rw [h3] at this; norm_num at this; linarith
    have h4 : Real.exp (-Real.eulerMascheroniConstant) > Real.exp (-(2 / 3)) :=
      Real.exp_lt_exp.2 (by linarith)
    have h5 : Real.exp (-(2 / 3)) * Real.exp (2 / 3) = 1 := by rw [← Real.exp_add]; simp
    have h6 : 0 < Real.exp (-(2 / 3)) := Real.exp_pos _
    nlinarith
  obtain ⟨z₁, hz₁⟩ := Filter.eventually_atTop.1 (hlim.eventually (lt_mem_nhds hhalf))
  refine ⟨max z₁ 3, fun z hz => ?_⟩
  have hz3 : 3 ≤ z := le_trans (le_max_right _ _) hz
  have hz1 := hz₁ z (le_trans (le_max_left _ _) hz)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hset : (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime = (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨h3.one_lt.le, by omega⟩, h3⟩
  rw [hset]
  have hmp : ArtinPrimitiveRoots.mertensProduct z =
      ∏ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := rfl
  rw [hmp] at hz1
  rw [Finset.prod_inv_distrib]
  set M := ∏ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) with hM
  have hMpos : 0 < M := by
    by_contra h; push Not at h
    nlinarith
  rw [inv_le_iff_one_le_mul₀ hMpos]
  nlinarith

lemma rankin_up_exp : Real.exp 4.2 ≤ 100 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 4.2 = Real.exp 1 ^ 4 * Real.exp 0.2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h3 : Real.exp 0.2 ≤ 1.25 := by
    have h1 := Real.add_one_le_exp (-(0.2 : ℝ))
    have h2 : Real.exp 0.2 * Real.exp (-(0.2 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp 0.2 := Real.exp_pos _
    nlinarith
  have h4 : Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 4
  rw [h2]
  have h5 : 0 ≤ Real.exp 0.2 := (Real.exp_pos _).le
  calc Real.exp 1 ^ 4 * Real.exp 0.2 ≤ 2.7182818286 ^ 4 * 1.25 :=
        mul_le_mul h4 h3 h5 (by positivity)
    _ ≤ 100 := by norm_num

theorem solution :
    ∃ z₀ : ℝ, ∀ (z Y : ℝ) (N : ℕ), z₀ ≤ z → z ≤ Y →
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => Y < d ∧ (Pplus d : ℝ) ≤ z), (1 : ℝ) / d ≤
        200 * Real.exp (-(Real.log Y / Real.log z)) * Real.log z := by
  obtain ⟨z₁, hz₁⟩ := rankin_up_mertens
  refine ⟨max z₁ (Real.exp 20), fun z Y N hz hzY => ?_⟩
  have hz20 : Real.exp 20 ≤ z := le_trans (le_max_right _ _) hz
  have hz0 : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz20
  have hY0 : 0 < Y := lt_of_lt_of_le hz0 hzY
  have hlogz20 : 20 ≤ Real.log z := by
    have := Real.log_le_log (Real.exp_pos _) hz20
    rwa [Real.log_exp] at this
  have hlogz : 0 < Real.log z := by linarith
  set σ := 1 / Real.log z with hσ
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ20 : σ ≤ 1 / 20 := by
    rw [hσ]; exact one_div_le_one_div_of_le (by norm_num) hlogz20
  have hσ1 : σ < 1 := by linarith
  have hσlz : σ * Real.log z = 1 := by rw [hσ]; field_simp
  have hlog5 : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  have hσ5 : σ * Real.log 5 ≤ 1 / 10 := by nlinarith
  set s := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime with hs
  have hsP : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hsv : ∀ p ∈ s, (p : ℝ) ≤ z := by
    intro p hp
    exact (Nat.le_floor_iff hz0.le).1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2
  obtain ⟨-, htail⟩ := p245h_rankin_split s hsP σ Y hσ0 hσ1 hY0
  have hratio := p245h_rankin_ratio s hsP z σ hsv hσ0 hσlz.le hσ5
  have hsum : ∑ p ∈ s, Real.log p / p ≤ Real.log z + 1 := by
    have h32 := hr_eq_3_2 2 z (by norm_num) (by linarith [Real.add_one_le_exp (Real.log z), Real.exp_log hz0])
    have hsub : s ⊆ (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) ≤ (p : ℝ)) := by
      intro p hp
      have hp' := hsP p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp', by exact_mod_cast hp'.two_le⟩
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    have hl2 : Real.log (z / 2) ≤ Real.log z := Real.log_le_log (by positivity) (by linarith)
    linarith
  set H := ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ with hH
  set K := ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹ with hK
  have hHle : H ≤ 2 * Real.log z := hz₁ z (le_trans (le_max_left _ _) hz)
  have hHpos : 0 < H := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hsP p hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_pos.2 (by linarith)
  have hexpo : 4 * σ * ∑ p ∈ s, Real.log p / p ≤ 4.2 := by
    have h1 : 4 * σ * ∑ p ∈ s, Real.log p / p ≤ 4 * σ * (Real.log z + 1) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    nlinarith
  have hKle : K ≤ 100 * (2 * Real.log z) := by
    calc K ≤ Real.exp (4 * σ * ∑ p ∈ s, Real.log p / p) * H := hratio
      _ ≤ Real.exp 4.2 * H := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexpo) hHpos.le
      _ ≤ 100 * (2 * Real.log z) :=
          mul_le_mul rankin_up_exp hHle hHpos.le (by norm_num)
  have hYσ : Y ^ (-σ) = Real.exp (-(Real.log Y / Real.log z)) := by
    rw [Real.rpow_def_of_pos hY0]
    congr 1
    rw [hσ]; ring
  have hsub : ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => Y < d ∧ (Pplus d : ℝ) ≤ z), (1 : ℝ) / d ≤
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => m.primeFactors ⊆ s ∧ Y < (m : ℝ)), (1 : ℝ) / m := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun m _ _ => by positivity)
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨hd.1, fun p hp => ?_, hd.2.1⟩
    have hpd : p ≤ Pplus d := by
      unfold Pplus
      exact le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)
    have hpz : (p : ℝ) ≤ z := le_trans (by exact_mod_cast hpd) hd.2.2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpp.one_lt.le, (Nat.le_floor_iff hz0.le).2 hpz⟩, hpp⟩
  have hfin := (hsub.trans (htail N))
  rw [hYσ] at hfin
  have hexp0 := Real.exp_pos (-(Real.log Y / Real.log z))
  calc _ ≤ Real.exp (-(Real.log Y / Real.log z)) * K := hfin
    _ ≤ Real.exp (-(Real.log Y / Real.log z)) * (100 * (2 * Real.log z)) :=
        mul_le_mul_of_nonneg_left hKle hexp0.le
    _ = 200 * Real.exp (-(Real.log Y / Real.log z)) * Real.log z := by ring
