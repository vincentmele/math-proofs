import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_prop_5_3_lower
import Theorems.Thm_L2MinusVanishing_lemma_4_5_kappa_limit

open L2MinusVanishing Filter Topology

namespace P245J54

/-- `w_L = L / (log L)^3`. -/
noncomputable def wL (L : ℝ) : ℝ := L / Real.log L ^ 3
/-- `z_L = ⌊w_L⌋ + 1`. -/
noncomputable def zL (L : ℝ) : ℝ := (⌊wL L⌋₊ : ℝ) + 1

lemma tendsto_wL : Tendsto wL atTop atTop := by
  have h : Tendsto (fun L : ℝ => Real.log L ^ 3 / (1 * L + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have h2 : Tendsto (fun L : ℝ => Real.log L ^ 3 / L) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    have : 0 < Real.log L := Real.log_pos hL
    simp only [Set.mem_Ioi]; positivity
  have h3 := tendsto_inv_nhdsGT_zero.comp h2
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  simp only [Function.comp, wL, inv_div]

lemma wL_pos {L : ℝ} (hL : 1 < L) : 0 < wL L := by
  have : 0 < Real.log L := Real.log_pos hL
  unfold wL; positivity

lemma zL_ge {L : ℝ} (hL : 1 < L) : wL L ≤ zL L := by
  unfold zL
  exact (Nat.lt_floor_add_one _).le

lemma zL_le {L : ℝ} (hL : 1 < L) : zL L ≤ wL L + 1 := by
  unfold zL
  have := Nat.floor_le (wL_pos hL).le
  linarith

lemma tendsto_zL : Tendsto zL atTop atTop :=
  tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL using zL_ge hL) tendsto_wL

/-- `VR (Qw w) = Vprod (⌊w⌋ + 1)`. -/
lemma VR_eq (w : ℝ) : VR (Qw w) = Vprod ((⌊w⌋₊ : ℝ) + 1) := by
  unfold VR Vprod Qw primesIcc5
  have hc : ⌈(⌊w⌋₊ : ℝ) + 1⌉₊ = ⌊w⌋₊ + 1 := by
    rw [show ((⌊w⌋₊ : ℝ) + 1) = ((⌊w⌋₊ + 1 : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  rw [hc]
  congr 1
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h5, hl⟩, hp⟩
    refine ⟨by omega, hp, h5, ?_⟩
    have : ℓ < ⌊w⌋₊ + 1 := by omega
    exact_mod_cast this
  · rintro ⟨hl, hp, h5, hlt⟩
    refine ⟨⟨h5, ?_⟩, hp⟩
    have : ℓ < ⌊w⌋₊ + 1 := by exact_mod_cast hlt
    omega

lemma log_Pw_le (w : ℝ) (hw : 0 ≤ w) : Real.log (Pw w : ℝ) ≤ Real.log 4 * w := by
  have h1 : Pw w ≤ primorial ⌊w⌋₊ := by
    unfold Pw primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro ℓ hℓ
      unfold Qw primesIcc5 at hℓ
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hℓ ⊢
      exact ⟨by omega, hℓ.2⟩
    · intro i hi _
      simp only [Finset.mem_filter] at hi
      exact hi.2.one_lt.le
  have h2 : (Pw w : ℝ) ≤ 4 ^ ⌊w⌋₊ := by
    have := primorial_le_four_pow ⌊w⌋₊
    exact_mod_cast h1.trans this
  have hP : 0 < (Pw w : ℝ) := by
    have : 0 < Pw w := by
      unfold Pw; apply Finset.prod_pos; intro ℓ hℓ
      unfold Qw primesIcc5 at hℓ
      simp only [Finset.mem_filter] at hℓ
      exact hℓ.2.pos
    exact_mod_cast this
  calc Real.log (Pw w : ℝ) ≤ Real.log ((4 : ℝ) ^ ⌊w⌋₊) := Real.log_le_log hP h2
    _ = ⌊w⌋₊ * Real.log 4 := by rw [Real.log_pow]
    _ ≤ w * Real.log 4 := mul_le_mul_of_nonneg_right (Nat.floor_le hw) (Real.log_nonneg (by norm_num))
    _ = Real.log 4 * w := by ring

lemma loglog_div : Tendsto (fun L : ℝ => Real.log (Real.log L) / Real.log L) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have := h.comp Real.tendsto_log_atTop
  refine this.congr (fun L => ?_)
  simp [Function.comp]

lemma inv_log : Tendsto (fun L : ℝ => 1 / Real.log L) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

lemma log_wL {L : ℝ} (hL : 1 < L) : Real.log (wL L) = Real.log L - 3 * Real.log (Real.log L) := by
  have h : 0 < Real.log L := Real.log_pos hL
  unfold wL
  rw [Real.log_div (by linarith) (by positivity), Real.log_pow]; push_cast; ring

lemma tendsto_ratio : Tendsto (fun L : ℝ => Real.log (zL L) / Real.log L) atTop (𝓝 1) := by
  have hlow : Tendsto (fun L : ℝ => 1 - 3 * (Real.log (Real.log L) / Real.log L)) atTop (𝓝 1) := by
    have := (loglog_div.const_mul 3).const_sub 1
    simpa using this
  have hup : Tendsto (fun L : ℝ => 1 / Real.log L * Real.log 2 + (1 - 3 * (Real.log (Real.log L) / Real.log L)))
      atTop (𝓝 1) := by
    have := ((inv_log.mul_const (Real.log 2)).add hlow)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (Real.exp 1)] with L hL hL2
    have hlog : 0 < Real.log L := Real.log_pos hL
    rw [le_div_iff₀ hlog]
    have h1 : Real.log (wL L) ≤ Real.log (zL L) := Real.log_le_log (wL_pos hL) (zL_ge hL)
    rw [log_wL hL] at h1
    have : (1 - 3 * (Real.log (Real.log L) / Real.log L)) * Real.log L = Real.log L - 3 * Real.log (Real.log L) := by
      field_simp
    rw [this]; exact h1
  · filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_wL.eventually_ge_atTop 1] with L hL hw1
    have hlog : 0 < Real.log L := Real.log_pos hL
    rw [div_le_iff₀ hlog]
    have hz : 0 < zL L := lt_of_lt_of_le (wL_pos hL) (zL_ge hL)
    have h1 : Real.log (zL L) ≤ Real.log (2 * wL L) :=
      Real.log_le_log hz (by have := zL_le hL; linarith)
    rw [Real.log_mul (by norm_num) (wL_pos hL).ne', log_wL hL] at h1
    have : (1 / Real.log L * Real.log 2 + (1 - 3 * (Real.log (Real.log L) / Real.log L))) * Real.log L =
        Real.log 2 + (Real.log L - 3 * Real.log (Real.log L)) := by
      field_simp
    rw [this]; exact h1

lemma tendsto_LV : Tendsto (fun L : ℝ => Real.log L ^ 2 * Vprod (zL L)) atTop (𝓝 kappa0) := by
  have h1 : Tendsto (fun L : ℝ => Real.log (zL L) ^ 2 * Vprod (zL L)) atTop (𝓝 kappa0) :=
    lemma_4_5_kappa_limit.comp tendsto_zL
  have h2 : Tendsto (fun L : ℝ => (Real.log (zL L) / Real.log L)⁻¹ ^ 2) atTop (𝓝 1) := by
    have := (tendsto_ratio.inv₀ one_ne_zero).pow 2
    simpa using this
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_wL.eventually_ge_atTop 1] with L hL hw1
  have hl : 0 < Real.log L := Real.log_pos hL
  have hz : 1 < zL L := by
    have h1 : 1 ≤ ⌊wL L⌋₊ := Nat.le_floor (by simpa using hw1)
    unfold zL
    have : (1 : ℝ) ≤ (⌊wL L⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  have hlz : 0 < Real.log (zL L) := Real.log_pos hz
  field_simp

end P245J54

namespace P245J54

/-- the comparison function -/
noncomputable def Bf (η : ℝ → ℝ) (C₂ : ℝ) (L : ℝ) : ℝ :=
  (1 / 2) * (1 + η (wL L)) * (Real.log L ^ 2 * Vprod (zL L)) +
    (Real.log 4 / Real.log L + C₂ * (Real.log L ^ 3 / L))

lemma tendsto_Bf (η : ℝ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (C₂ : ℝ) :
    Tendsto (Bf η C₂) atTop (𝓝 (kappa0 / 2)) := by
  have h1 : Tendsto (fun L : ℝ => η (wL L)) atTop (𝓝 0) := hη.comp tendsto_wL
  have h2 : Tendsto (fun L : ℝ => Real.log 4 / Real.log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 : Tendsto (fun L : ℝ => Real.log L ^ 3 / L) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
    simpa using this
  have := (((h1.const_add 1).const_mul (1 / 2)).mul tendsto_LV).add (h2.add (h3.const_mul C₂))
  have e : (1 / 2 : ℝ) * (1 + 0) * kappa0 + (0 + C₂ * 0) = kappa0 / 2 := by ring
  rw [e] at this
  exact this

end P245J54

open P245J54 in
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      0 < (V1count x : ℝ) ∧ Real.log (x / (V1count x : ℝ)) ≤ (kappa0 / 2 + ε) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2) := by
  obtain ⟨η, hη, w₂, x₀, C'', hmain⟩ := prop_5_3_lower
  set C₂ := max C'' 0 with hC₂
  have hev : ∀ᶠ L : ℝ in atTop, 1 < L ∧ w₂ ≤ wL L ∧ 1 ≤ wL L ∧ Real.exp 2 ≤ L ∧ Bf η C₂ L < kappa0 / 2 + ε := by
    refine (eventually_gt_atTop 1).and ?_
    refine ((tendsto_wL.eventually_ge_atTop w₂)).and ?_
    refine ((tendsto_wL.eventually_ge_atTop 1)).and ?_
    refine ((eventually_ge_atTop (Real.exp 2))).and ?_
    exact (tendsto_Bf η hη C₂).eventually (gt_mem_nhds (by linarith))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  refine ⟨max x₀ (Real.exp (Real.exp L₁)), fun x hx => ?_⟩
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp (Real.exp L₁) ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  set L := Real.log (Real.log x) with hLdef
  have hL1 : L₁ ≤ L := by
    have h1 : Real.exp L₁ ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hxe
      rwa [Real.log_exp] at this
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  obtain ⟨hL1', hw2, hw1, hLe2, hB⟩ := hL₁ L hL1
  set l := Real.log L with hl
  have hlpos : 0 < l := Real.log_pos hL1'
  have hl2 : 2 ≤ l := by
    have := Real.log_le_log (Real.exp_pos _) hLe2
    rwa [Real.log_exp] at this
  set w := wL L with hw
  have hLpos : 0 < L := by linarith
  have hwL : w ≤ L := by
    have : w = L / l ^ 3 := rfl
    rw [this, div_le_iff₀ (by positivity)]
    have : 1 ≤ l ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hPw : Real.log (Pw w : ℝ) ≤ L / 2 := by
    refine (log_Pw_le w (by linarith)).trans ?_
    have : Real.log 4 * w = Real.log 4 / l ^ 3 * L := by
      rw [hw]; unfold wL; rw [← hl]; ring
    rw [this]
    have h4 : Real.log 4 ≤ 2 := by
      have := Real.log_two_lt_d9
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    have h8 : 8 ≤ l ^ 3 := by nlinarith [sq_nonneg l]
    have : Real.log 4 / l ^ 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith
  obtain ⟨hV, hlog⟩ := hmain x w hx0 hw2 hwL hPw
  refine ⟨hV, ?_⟩
  have hlogw0 : 0 ≤ Real.log w := Real.log_nonneg hw1
  have hlogw : Real.log w ≤ l := Real.log_le_log (by linarith) hwL
  have hC2 : C'' * Real.log w ≤ C₂ * l := by
    calc C'' * Real.log w ≤ C₂ * Real.log w := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogw0
      _ ≤ C₂ * l := mul_le_mul_of_nonneg_left hlogw (le_max_right _ _)
  have hVR : VR (Qw w) = Vprod (zL L) := VR_eq w
  have hlogP := log_Pw_le w (by linarith)
  -- the bound
  have hbound : Real.log (x / (V1count x : ℝ)) ≤
      (1 / 2) * Vprod (zL L) * (1 + η w) * L + Real.log 4 * w + C₂ * l := by
    rw [hVR] at hlog; linarith
  have hBL : (1 / 2) * Vprod (zL L) * (1 + η w) * L + Real.log 4 * w + C₂ * l =
      Bf η C₂ L * (L / l ^ 2) := by
    have hBf : Bf η C₂ L = (1 / 2) * (1 + η w) * (l ^ 2 * Vprod (zL L)) +
        (Real.log 4 / l + C₂ * (l ^ 3 / L)) := rfl
    have hww : w = L / l ^ 3 := rfl
    rw [hBf]
    rw [hww]
    field_simp
    ring
  rw [hBL] at hbound
  calc Real.log (x / (V1count x : ℝ)) ≤ Bf η C₂ L * (L / l ^ 2) := hbound
    _ ≤ (kappa0 / 2 + ε) * (L / l ^ 2) :=
        mul_le_mul_of_nonneg_right hB.le (by positivity)
