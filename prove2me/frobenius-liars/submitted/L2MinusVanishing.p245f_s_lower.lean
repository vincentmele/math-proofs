import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_4_7_shifted_sieve

open L2MinusVanishing Filter Topology

namespace P245FSLower

lemma li_ge (t : ℝ) (ht : 2 ≤ t) : (t - 2) / Real.log t ≤ li t := by
  unfold li
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  have hcont : ContinuousOn (fun s : ℝ => 1 / Real.log s) (Set.uIcc 2 t) := by
    rw [Set.uIcc_of_le ht]
    intro s hs
    have hs1 : 1 < s := by have := hs.1; linarith
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.div (Real.continuousAt_log (by linarith)) (Real.log_pos hs1).ne'
  have h := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := 1 / Real.log t)) hcont.intervalIntegrable
    (fun s hs => by
      have hs1 : 1 < s := by have := hs.1; linarith
      exact one_div_le_one_div_of_le (Real.log_pos hs1) (Real.log_le_log (by linarith) hs.2))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  calc (t - 2) / Real.log t = (t - 2) * (1 / Real.log t) := by ring
    _ ≤ _ := h

lemma V_nonneg (z : ℝ) : 0 ≤ Vprod z := by
  unfold Vprod
  apply Finset.prod_nonneg
  intro l hl
  simp only [Finset.mem_filter] at hl
  have h5 : (5 : ℝ) ≤ l := by exact_mod_cast hl.2.2.1
  have : 2 / ((l : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

lemma bracket (u : ℝ) (hu : Real.exp 12 ≤ u) :
    1 ≤ Real.log u - Real.log (Real.log (3 * u)) - Real.log 4 - 2 := by
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have hlu : 12 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos _) hu
    rwa [Real.log_exp] at this
  have h3 : Real.log (3 * u) = Real.log 3 + Real.log u := Real.log_mul (by norm_num) hu0.ne'
  have h6 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2' := Real.log_two_lt_d9
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hl3 : 0 < Real.log (3 * u) := by
    rw [h3]; have : 0 < Real.log 3 := Real.log_pos (by norm_num); linarith
  have h4 : Real.log (Real.log (3 * u)) ≤ Real.log (3 * u) / 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log (3 * u) / 2 by positivity)
    rw [Real.log_div hl3.ne' (by norm_num)] at this
    linarith
  nlinarith

lemma err_small (C δ : ℝ) (hδ : 0 < δ) :
    ∃ Λ : ℝ, ∀ w : ℝ, Λ ≤ w → |C| * (Real.exp (-(w / 4)) + 1 / w ^ 2) ≤ δ := by
  have h1 : Tendsto (fun w : ℝ => Real.exp (-(w / 4))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const (by norm_num)))
  have h2 : Tendsto (fun w : ℝ => 1 / w ^ 2) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).inv_tendsto_atTop (α := ℝ)
    refine this.congr (fun w => ?_)
    simp [one_div]
  have t : Tendsto (fun w : ℝ => |C| * (Real.exp (-(w / 4)) + 1 / w ^ 2)) atTop (𝓝 0) := by
    simpa using (h1.add h2).const_mul |C|
  obtain ⟨Λ, h⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds hδ))
  exact ⟨Λ, fun w hw => (h w hw).le⟩

theorem main (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ Λ : ℝ, ∀ w t : ℝ, Λ ≤ w → Real.exp (w ^ 2) ≤ t →
      (1 - δ) ^ 2 * (t / (2 * Real.log t)) * Vprod (Real.exp w) ≤ (Ssifted t (Real.exp w) : ℝ) := by
  obtain ⟨t₁, C, hC⟩ := lemma_4_7_shifted_sieve
  obtain ⟨Λ1, hΛ1⟩ := err_small C δ h0
  have hδ2 : 0 < 2 / δ := by positivity
  have hE12 : 13 ≤ Real.exp 12 := by have := Real.add_one_le_exp (12 : ℝ); linarith
  refine ⟨max Λ1 (max t₁ (4 + 2 / δ + 2 * Real.exp 12)), fun w t hw ht => ?_⟩
  have hwΛ1 : Λ1 ≤ w := le_trans (le_max_left _ _) hw
  have hwt1 : t₁ ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
  have hwbig : 4 + 2 / δ + 2 * Real.exp 12 ≤ w :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
  have hw4 : 4 < w := by linarith
  have hw7 : 7 ≤ w := by linarith
  have hw2δ : 2 / δ ≤ w := by linarith
  have hw12 : 2 * Real.exp 12 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  -- t is large
  have hexp : w ^ 2 + 1 ≤ Real.exp (w ^ 2) := Real.add_one_le_exp _
  have htw : w ≤ t := by nlinarith
  have ht4 : 4 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : t₁ ≤ t := by linarith
  have htδ : 2 / δ ≤ t := by linarith
  set L := Real.log t with hL
  have hLw : w ^ 2 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) ht
    rwa [Real.log_exp] at this
  have hL16 : 16 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  have htL : Real.exp L = t := Real.exp_log ht0
  -- z = exp w
  have hz5 : 5 < Real.exp w := by
    have h4 : Real.exp 4 < Real.exp w := Real.exp_lt_exp.2 hw4
    have : (4 : ℝ) + 1 ≤ Real.exp 4 := Real.add_one_le_exp 4
    linarith
  have hlogz : Real.log (Real.exp w) = w := Real.log_exp w
  -- li t
  have hli := li_ge t (by linarith)
  have hli1 : (1 - δ) * t / L ≤ (t - 2) / L := by
    apply div_le_div_of_nonneg_right _ hL0.le
    have : 2 ≤ δ * t := by rwa [div_le_iff₀ h0, mul_comm] at htδ
    nlinarith
  have hli2 : t / (2 * L) ≤ (t - 2) / L := by
    rw [div_le_div_iff₀ (by positivity) hL0]; nlinarith
  -- z ≤ li t / 2
  have hbig : 8 * Real.exp w ≤ Real.exp (w ^ 2 / 2) := by
    have h1' : Real.exp (w ^ 2 / 2) = Real.exp w * Real.exp (w ^ 2 / 2 - w) := by
      rw [← Real.exp_add]; ring_nf
    have h2' : w ≤ w ^ 2 / 2 - w := by nlinarith
    have h3' : Real.exp w ≤ Real.exp (w ^ 2 / 2 - w) := Real.exp_le_exp.2 h2'
    have h4' : w + 1 ≤ Real.exp w := Real.add_one_le_exp w
    rw [h1']
    nlinarith [Real.exp_pos w]
  have hE2 : L / 2 + 1 ≤ Real.exp (L / 2) := Real.add_one_le_exp _
  have hEw : Real.exp (w ^ 2 / 2) ≤ Real.exp (L / 2) := Real.exp_le_exp.2 (by linarith)
  have hsq : Real.exp (L / 2) * Real.exp (L / 2) = t := by
    rw [← Real.exp_add, show L / 2 + L / 2 = L by ring, htL]
  have hzt : Real.exp w ≤ t / (4 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have hE0 := Real.exp_pos (L / 2)
    have hew := Real.exp_pos w
    have hLE : L ≤ 2 * Real.exp (L / 2) := by linarith
    have h8 : 8 * Real.exp w ≤ Real.exp (L / 2) := le_trans hbig hEw
    calc Real.exp w * (4 * L) ≤ Real.exp w * (4 * (2 * Real.exp (L / 2))) := by gcongr
      _ = (8 * Real.exp w) * Real.exp (L / 2) := by ring
      _ ≤ Real.exp (L / 2) * Real.exp (L / 2) := by gcongr
      _ = t := hsq
  have hzle : Real.exp w ≤ li t / 2 := by
    have : t / (4 * L) ≤ li t / 2 := by
      have : t / (4 * L) = (t / (2 * L)) / 2 := by field_simp; ring
      rw [this]
      have := le_trans hli2 hli
      linarith
    linarith
  -- u
  set u := Real.log (li t / 2) / Real.log (Real.exp w) with hu
  have hlit : t / (4 * L) ≤ li t / 2 := by
    have : t / (4 * L) = (t / (2 * L)) / 2 := by field_simp; ring
    rw [this]
    have := le_trans hli2 hli
    linarith
  have hlogli : L / 2 ≤ Real.log (li t / 2) := by
    have h1' : Real.log (t / (4 * L)) ≤ Real.log (li t / 2) :=
      Real.log_le_log (by positivity) hlit
    have h2' : Real.log (t / (4 * L)) = L - (Real.log 4 + Real.log L) := by
      rw [Real.log_div ht0.ne' (by positivity), Real.log_mul (by norm_num) hL0.ne']
    have h3' := Real.log_le_sub_one_of_pos (show 0 < L / 4 by positivity)
    rw [Real.log_div hL0.ne' (by norm_num)] at h3'
    have h4' : Real.log 4 < 1.4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [this]; have := Real.log_two_lt_d9; linarith
    linarith
  have hu2 : w / 2 ≤ u := by
    rw [hu, hlogz, le_div_iff₀ hw0]
    nlinarith
  have hu12 : Real.exp 12 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hbr := bracket u hu12
  -- the sieve bound
  have hmain := hC t ht1 (Real.exp w) hz5 hzle
  set M := li t / 2 * Vprod (Real.exp w) with hM
  have hli0 : 0 < li t / 2 := lt_of_lt_of_le (by positivity) hzle
  have hV0 := V_nonneg (Real.exp w)
  have hM0 : 0 ≤ M := mul_nonneg hli0.le hV0
  have hexpo : -(Real.log (li t / 2) / Real.log (Real.exp w)) / 2 *
      (Real.log (Real.log (li t / 2) / Real.log (Real.exp w)) -
        Real.log (Real.log (3 * (Real.log (li t / 2) / Real.log (Real.exp w)))) - Real.log 4 - 2) ≤
      -(w / 4) := by
    rw [← hu]
    have : -u / 2 * (Real.log u - Real.log (Real.log (3 * u)) - Real.log 4 - 2) ≤ -u / 2 * 1 := by
      apply mul_le_mul_of_nonpos_left hbr (by linarith)
    linarith
  have hEle := Real.exp_le_exp.2 hexpo
  have hinvL : 1 / L ≤ 1 / w ^ 2 := one_div_le_one_div_of_le (by positivity) hLw
  have herr : C * M * (Real.exp (-(Real.log (li t / 2) / Real.log (Real.exp w)) / 2 *
      (Real.log (Real.log (li t / 2) / Real.log (Real.exp w)) -
        Real.log (Real.log (3 * (Real.log (li t / 2) / Real.log (Real.exp w)))) - Real.log 4 - 2)) +
      1 / Real.log t) ≤ δ * M := by
    have hpos : 0 ≤ Real.exp (-(Real.log (li t / 2) / Real.log (Real.exp w)) / 2 *
      (Real.log (Real.log (li t / 2) / Real.log (Real.exp w)) -
        Real.log (Real.log (3 * (Real.log (li t / 2) / Real.log (Real.exp w)))) - Real.log 4 - 2)) +
      1 / Real.log t := by positivity
    have hb : (Real.exp (-(Real.log (li t / 2) / Real.log (Real.exp w)) / 2 *
      (Real.log (Real.log (li t / 2) / Real.log (Real.exp w)) -
        Real.log (Real.log (3 * (Real.log (li t / 2) / Real.log (Real.exp w)))) - Real.log 4 - 2)) +
      1 / Real.log t) ≤ Real.exp (-(w / 4)) + 1 / w ^ 2 := by
      rw [← hL]; linarith
    calc C * M * _ ≤ |C| * M * _ := by
          apply mul_le_mul_of_nonneg_right _ hpos
          exact mul_le_mul_of_nonneg_right (le_abs_self C) hM0
      _ ≤ |C| * M * (Real.exp (-(w / 4)) + 1 / w ^ 2) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg C) hM0)
      _ = (|C| * (Real.exp (-(w / 4)) + 1 / w ^ 2)) * M := by ring
      _ ≤ δ * M := mul_le_mul_of_nonneg_right (hΛ1 w hwΛ1) hM0
  have hS := (abs_le.1 hmain).1
  have hlow : (1 - δ) * M ≤ (Ssifted t (Real.exp w) : ℝ) := by linarith
  have hM' : (1 - δ) * (t / (2 * L)) * Vprod (Real.exp w) ≤ M := by
    rw [hM]
    have : (1 - δ) * (t / (2 * L)) ≤ li t / 2 := by
      have : (1 - δ) * t / L / 2 ≤ li t / 2 := by linarith
      have e : (1 - δ) * (t / (2 * L)) = (1 - δ) * t / L / 2 := by field_simp
      linarith
    exact mul_le_mul_of_nonneg_right this hV0
  have h1δ : 0 ≤ 1 - δ := by linarith
  calc (1 - δ) ^ 2 * (t / (2 * Real.log t)) * Vprod (Real.exp w)
      = (1 - δ) * ((1 - δ) * (t / (2 * L)) * Vprod (Real.exp w)) := by rw [← hL]; ring
    _ ≤ (1 - δ) * M := mul_le_mul_of_nonneg_left hM' h1δ
    _ ≤ _ := hlow

end P245FSLower

open P245FSLower in
theorem solution (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ Λ : ℝ, ∀ w t : ℝ, Λ ≤ w → Real.exp (w ^ 2) ≤ t →
      (1 - δ) ^ 2 * (t / (2 * Real.log t)) * Vprod (Real.exp w) ≤ (Ssifted t (Real.exp w) : ℝ) :=
  main δ h0 h1
