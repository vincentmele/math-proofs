import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_prop_3_1_density
import Theorems.Thm_L2MinusVanishing_thm_1_3_ii_upper
import Theorems.Thm_L2MinusVanishing_thm_1_3_iii_lower

open L2MinusVanishing Filter Topology

namespace P245CCor

/-- `π(x; 12, 1) ≤ π(⌊x⌋)`. -/
lemma pi12_le (x : ℝ) : (piAP x 12 1 : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have h : piAP x 12 1 ≤ Nat.primeCounting ⌊x⌋₊ := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_eq_card_filter_range]
    unfold piAP
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2.1⟩
  exact_mod_cast h

/-- Chebyshev's bound, in the form used below. -/
lemma cheb : ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x :=
  Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)

lemma small_log (r C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ r ≤ δ * x := by
  have h := (isLittleO_log_rpow_rpow_atTop r (zero_lt_one : (0 : ℝ) < 1)).bound
    (show 0 < δ / (|C| + 1) by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  rw [Real.rpow_one] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < x)] at hx
  have h0 : 0 ≤ |Real.log x ^ r| := abs_nonneg _
  have h1 : C * Real.log x ^ r ≤ |C| * |Real.log x ^ r| := by
    calc C * Real.log x ^ r ≤ |C * Real.log x ^ r| := le_abs_self _
      _ = |C| * |Real.log x ^ r| := abs_mul _ _
  have h2 : (|C| + 1) * |Real.log x ^ r| ≤ δ * x := by
    have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ |C| + 1)
    calc (|C| + 1) * |Real.log x ^ r| ≤ (|C| + 1) * (δ / (|C| + 1) * x) := this
      _ = δ * x := by field_simp
  nlinarith [abs_nonneg C]

lemma tend_exp : Tendsto (fun x : ℝ => Real.exp (-(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ)))
    atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h2 : Tendsto (fun y : ℝ => y ^ (1 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h3 := h2.comp h1
  have h4 : Tendsto (fun x : ℝ => -(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ)) atTop atBot :=
    h3.const_mul_atTop_of_neg (by norm_num)
  exact Real.tendsto_exp_atBot.comp h4

lemma tend_inv_log : Tendsto (fun x : ℝ => 1 / Real.log x) atTop (𝓝 0) := by
  have := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  simpa [Function.comp_def, one_div] using this

lemma tend_inv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
  simpa [one_div] using tendsto_inv_atTop_zero

lemma main1 (C1 CG xG : ℝ)
    (hC1 : ∀ x : ℝ, 1 ≤ x → |(Zcount x : ℝ) - (x / 6 - (piAP x 12 1 : ℝ) - (V1count x : ℝ))| ≤ C1)
    (hG : ∀ x : ℝ, xG ≤ x → (V1count x : ℝ) ≤
      CG * x * Real.exp (-(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ))) :
    Tendsto (fun x : ℝ => ((Zcount x : ℝ) - x / 6) / x) atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => (Real.log 4 + 1) * (1 / Real.log x) +
      |CG| * Real.exp (-(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ)) + |C1| * (1 / x)) atTop (𝓝 0) := by
    have := ((tend_inv_log.const_mul (Real.log 4 + 1)).add (tend_exp.const_mul |CG|)).add
      (tend_inv.const_mul |C1|)
    simpa using this
  refine squeeze_zero_norm' ?_ t
  filter_upwards [eventually_gt_atTop (1 : ℝ), cheb, eventually_ge_atTop xG] with x hx1 hch hxG
  have hxp : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx1
  set E := Real.exp (-(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have h1 := hC1 x hx1.le
  have h2 := pi12_le x
  have h3 := hG x hxG
  have h4 : (Real.log 4 + 1) * x / Real.log x = (Real.log 4 + 1) * (1 / Real.log x) * x := by
    field_simp
  have h5 : |CG| * x * E ≥ CG * x * E := by
    have : CG ≤ |CG| := le_abs_self _
    nlinarith [mul_nonneg hxp.le hE0]
  have h6 : (0 : ℝ) ≤ V1count x := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ piAP x 12 1 := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hxp, div_le_iff₀ hxp]
  have e : ((Real.log 4 + 1) * (1 / Real.log x) + |CG| * E + |C1| * (1 / x)) * x =
      (Real.log 4 + 1) * (1 / Real.log x) * x + |CG| * x * E + |C1| := by field_simp
  rw [e]
  have hc1 : C1 ≤ |C1| := le_abs_self _
  have hc1' : -|C1| ≤ -C1 := neg_le_neg hc1
  rw [abs_le] at h1 ⊢
  constructor <;> nlinarith [h1.1, h1.2, abs_nonneg C1, neg_abs_le C1, le_abs_self C1]

lemma main2 (C2 CG xG : ℝ)
    (hC2 : ∀ x : ℝ, 3 ≤ x →
      |(Vstar x : ℝ) - (x / 3 - (Nat.primeCounting ⌊x⌋₊ : ℝ) + (piAP x 12 1 : ℝ) + (V1count x : ℝ))| ≤ C2)
    (hG : ∀ x : ℝ, xG ≤ x → (V1count x : ℝ) ≤
      CG * x * Real.exp (-(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ))) :
    Tendsto (fun x : ℝ => ((Vstar x : ℝ) - x / 3) / x) atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => (Real.log 4 + 1) * (1 / Real.log x) +
      |CG| * Real.exp (-(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ)) + |C2| * (1 / x)) atTop (𝓝 0) := by
    have := ((tend_inv_log.const_mul (Real.log 4 + 1)).add (tend_exp.const_mul |CG|)).add
      (tend_inv.const_mul |C2|)
    simpa using this
  refine squeeze_zero_norm' ?_ t
  filter_upwards [eventually_ge_atTop (3 : ℝ), cheb, eventually_ge_atTop xG] with x hx3 hch hxG
  have hx1 : (1 : ℝ) < x := by linarith
  have hxp : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx1
  set E := Real.exp (-(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have h1 := hC2 x hx3
  have h2 := pi12_le x
  have h3 := hG x hxG
  have h4 : (Real.log 4 + 1) * x / Real.log x = (Real.log 4 + 1) * (1 / Real.log x) * x := by
    field_simp
  have h5 : |CG| * x * E ≥ CG * x * E := by
    have : CG ≤ |CG| := le_abs_self _
    nlinarith [mul_nonneg hxp.le hE0]
  have h6 : (0 : ℝ) ≤ V1count x := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ piAP x 12 1 := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hxp, div_le_iff₀ hxp]
  have e : ((Real.log 4 + 1) * (1 / Real.log x) + |CG| * E + |C2| * (1 / x)) * x =
      (Real.log 4 + 1) * (1 / Real.log x) * x + |CG| * x * E + |C2| := by field_simp
  rw [e]
  rw [abs_le] at h1 ⊢
  constructor <;> nlinarith [h1.1, h1.2, abs_nonneg C2, neg_abs_le C2, le_abs_self C2]

lemma main3 (C1 c x0 : ℝ) (hc : 0 < c)
    (hC1 : ∀ x : ℝ, 1 ≤ x → |(Zcount x : ℝ) - (x / 6 - (piAP x 12 1 : ℝ) - (V1count x : ℝ))| ≤ C1)
    (hV : ∀ x : ℝ, x0 ≤ x → c * x * Real.log x ^ (-(1 / 2 : ℝ)) ≤ (V1count x : ℝ)) :
    Tendsto (fun x : ℝ => (x / 6 - (Zcount x : ℝ)) / (V1count x : ℝ)) atTop (𝓝 1) := by
  have t : Tendsto (fun x : ℝ => (Real.log 4 + 1 + 1) / c * Real.log x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
    simpa [Function.comp_def] using this.const_mul ((Real.log 4 + 1 + 1) / c)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ t
  filter_upwards [eventually_gt_atTop (1 : ℝ), cheb, eventually_ge_atTop x0,
    small_log 1 |C1| 1 one_pos] with x hx1 hch hx0 hsm
  have hxp : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hs : 0 < Real.log x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL _
  set s := Real.log x ^ (-(1 / 2 : ℝ)) with hsdef
  have hss : s * s = 1 / Real.log x := by
    rw [hsdef, ← Real.rpow_add hL]
    norm_num
    rw [Real.rpow_neg_one]
  have hVx := hV x hx0
  have hVpos : 0 < (V1count x : ℝ) := lt_of_lt_of_le (by positivity) hVx
  have h1 := hC1 x hx1.le
  have h2 := pi12_le x
  have h7 : (0 : ℝ) ≤ piAP x 12 1 := Nat.cast_nonneg _
  rw [Real.rpow_one] at hsm
  -- |C1| ≤ x / log x
  have hC1x : |C1| ≤ 1 * x / Real.log x := by
    rw [le_div_iff₀ hL]; linarith
  have hpi : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x := hch
  have hnum : |x / 6 - (Zcount x : ℝ) - V1count x| ≤ (Real.log 4 + 1 + 1) * x * (s * s) := by
    rw [hss]
    have e : (Real.log 4 + 1 + 1) * x * (1 / Real.log x) =
        (Real.log 4 + 1) * x / Real.log x + 1 * x / Real.log x := by field_simp
    rw [e]
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [h1.1, h1.2, le_abs_self C1, neg_abs_le C1]
  have key : x / 6 - (Zcount x : ℝ) - V1count x = (x / 6 - (Zcount x : ℝ)) - V1count x := rfl
  have hrw : (x / 6 - (Zcount x : ℝ)) / (V1count x : ℝ) - 1 =
      (x / 6 - (Zcount x : ℝ) - V1count x) / (V1count x : ℝ) := by
    field_simp
  rw [Real.norm_eq_abs, hrw, abs_div, abs_of_pos hVpos, div_le_iff₀ hVpos]
  have hK : 0 ≤ (Real.log 4 + 1 + 1) / c * s := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  calc |x / 6 - (Zcount x : ℝ) - V1count x| ≤ (Real.log 4 + 1 + 1) * x * (s * s) := hnum
    _ = (Real.log 4 + 1 + 1) / c * s * (c * x * s) := by field_simp
    _ ≤ (Real.log 4 + 1 + 1) / c * s * (V1count x : ℝ) := mul_le_mul_of_nonneg_left hVx hK

lemma main4 (C1 : ℝ)
    (hC1 : ∀ x : ℝ, 1 ≤ x → |(Zcount x : ℝ) - (x / 6 - (piAP x 12 1 : ℝ) - (V1count x : ℝ))| ≤ C1)
    (ε : ℝ) (hε : 0 < ε) (c x0 : ℝ) (hc : 0 < c)
    (hV : ∀ x : ℝ, x0 ≤ x → c * x * Real.log x ^ (-ε) ≤ (V1count x : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      c * x * Real.log x ^ (-ε) ≤ x / 6 - (Zcount x : ℝ) := by
  refine ⟨c / 2, by positivity, ?_⟩
  have h := small_log ε |C1| (c / 2) (by positivity)
  rw [eventually_atTop] at h
  obtain ⟨x1, hx1⟩ := h
  refine ⟨max (max x0 x1) 2, fun x hx => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hxp : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : 0 < Real.log x ^ ε := Real.rpow_pos_of_pos hL _
  have hn : Real.log x ^ (-ε) = (Real.log x ^ ε)⁻¹ := Real.rpow_neg hL.le _
  have h1 := hC1 x (by linarith)
  have h7 : (0 : ℝ) ≤ piAP x 12 1 := Nat.cast_nonneg _
  have hs := hx1 x hx1'
  have hV' := hV x hx0
  have hbd : |C1| ≤ c / 2 * x * Real.log x ^ (-ε) := by
    rw [hn, ← div_eq_mul_inv, le_div_iff₀ hp]
    exact hs
  rw [abs_le] at h1
  nlinarith [h1.1, h1.2, le_abs_self C1, neg_abs_le C1]

end P245CCor
open P245CCor in
theorem solution :
    Tendsto (fun x : ℝ => ((Zcount x : ℝ) - x / 6) / x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => ((Vstar x : ℝ) - x / 3) / x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => (x / 6 - (Zcount x : ℝ)) / (V1count x : ℝ)) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      c * x * Real.log x ^ (-ε) ≤ x / 6 - (Zcount x : ℝ) := by
  obtain ⟨-, ⟨C1, hC1⟩, ⟨C2, hC2⟩⟩ := L2MinusVanishing.prop_3_1_density
  obtain ⟨CG, xG, hG⟩ := L2MinusVanishing.thm_1_3_ii_upper.2
  have hG' : ∀ x : ℝ, max xG 1 ≤ x → (V1count x : ℝ) ≤
      CG * x * Real.exp (-(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ)) :=
    fun x hx => hG x (le_trans (le_max_left _ _) hx)
  refine ⟨main1 C1 CG xG hC1 hG, main2 C2 CG xG hC2 hG, ?_, ?_⟩
  · obtain ⟨c, hc, x0, hV⟩ := L2MinusVanishing.thm_1_3_iii_lower (1 / 2) (by norm_num)
    exact main3 C1 c x0 hc hC1 (by simpa using hV)
  · intro ε hε
    obtain ⟨c, hc, x0, hV⟩ := L2MinusVanishing.thm_1_3_iii_lower ε hε
    exact main4 C1 hC1 ε hε c x0 hc hV
