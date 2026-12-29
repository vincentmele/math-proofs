import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_11_shifted_sieve_subsets
import Theorems.Thm_L2MinusVanishing_p245f_abel

open L2MinusVanishing Filter Topology

namespace P245KStep4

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

lemma VR_nonneg (R : Finset ℕ) (hR : ∀ ℓ ∈ R, 5 ≤ ℓ) : 0 ≤ VR R := by
  unfold VR
  apply Finset.prod_nonneg
  intro l hl
  have h5 : (5 : ℝ) ≤ l := by exact_mod_cast hR l hl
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

/-- the error function -/
noncomputable def eps (C w : ℝ) : ℝ := |C| * (Real.exp (-(w / 4)) + 1 / w ^ 2) + 2 * Real.exp (-(w ^ 2))

theorem pointwise : ∃ Λ C : ℝ, ∀ (w t : ℝ) (R : Finset ℕ), Λ ≤ w → Real.exp (w ^ 2) ≤ t →
    (∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) < Real.exp w) →
      (1 - eps C w) * (t / (2 * Real.log t)) * VR R ≤ (SR t R : ℝ) := by
  obtain ⟨t₁, C, hC⟩ := lemma_4_11_shifted_sieve_subsets
  have hE12 : 13 ≤ Real.exp 12 := by have := Real.add_one_le_exp (12 : ℝ); linarith
  refine ⟨max t₁ (4 + 2 * Real.exp 12), C, fun w t R hw ht hR => ?_⟩
  have hwt1 : t₁ ≤ w := le_trans (le_max_left _ _) hw
  have hwbig : 4 + 2 * Real.exp 12 ≤ w := le_trans (le_max_right _ _) hw
  have hw4 : 4 < w := by linarith
  have hw7 : 7 ≤ w := by linarith
  have hw12 : 2 * Real.exp 12 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have hexp : w ^ 2 + 1 ≤ Real.exp (w ^ 2) := Real.add_one_le_exp _
  have htw : w ≤ t := by nlinarith
  have ht4 : 4 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : t₁ ≤ t := by linarith
  set L := Real.log t with hL
  have hLw : w ^ 2 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) ht
    rwa [Real.log_exp] at this
  have hL16 : 16 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  have htL : Real.exp L = t := Real.exp_log ht0
  have hz5 : 5 < Real.exp w := by
    have h4 : Real.exp 4 < Real.exp w := Real.exp_lt_exp.2 hw4
    have : (4 : ℝ) + 1 ≤ Real.exp 4 := Real.add_one_le_exp 4
    linarith
  have hlogz : Real.log (Real.exp w) = w := Real.log_exp w
  have hli := li_ge t (by linarith)
  have hli2 : t / (2 * L) ≤ (t - 2) / L := by
    rw [div_le_div_iff₀ (by positivity) hL0]; nlinarith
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
  have hlit : t / (4 * L) ≤ li t / 2 := by
    have : t / (4 * L) = (t / (2 * L)) / 2 := by field_simp; ring
    rw [this]
    have := le_trans hli2 hli
    linarith
  have hzle : Real.exp w ≤ li t / 2 := le_trans hzt hlit
  set u := Real.log (li t / 2) / Real.log (Real.exp w) with hu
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
  have hmain := hC t ht1 (Real.exp w) hz5 hzle R hR
  set M := li t / 2 * VR R with hM
  have hli0 : 0 < li t / 2 := lt_of_lt_of_le (by positivity) hzle
  have hV0 := VR_nonneg R (fun ℓ hℓ => (hR ℓ hℓ).2.1)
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
  set E := |C| * (Real.exp (-(w / 4)) + 1 / w ^ 2) with hEdef
  have herr : C * M * (Real.exp (-(Real.log (li t / 2) / Real.log (Real.exp w)) / 2 *
      (Real.log (Real.log (li t / 2) / Real.log (Real.exp w)) -
        Real.log (Real.log (3 * (Real.log (li t / 2) / Real.log (Real.exp w)))) - Real.log 4 - 2)) +
      1 / Real.log t) ≤ E * M := by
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
      _ = E * M := by rw [hEdef]; ring
  have hS := (abs_le.1 hmain).1
  have hlow : (1 - E) * M ≤ (SR t R : ℝ) := by linarith
  have hM' : (1 - 2 / t) * (t / (2 * L)) * VR R ≤ M := by
    rw [hM]
    have : (1 - 2 / t) * (t / (2 * L)) ≤ li t / 2 := by
      have e : (1 - 2 / t) * (t / (2 * L)) = (t - 2) / L / 2 := by field_simp
      rw [e]
      have := le_trans hli2 hli
      have h2 : (t - 2) / L / 2 ≤ li t / 2 := by linarith
      exact h2
    exact mul_le_mul_of_nonneg_right this hV0
  have h2t : 2 / t ≤ 2 * Real.exp (-(w ^ 2)) := by
    rw [Real.exp_neg, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) ht) (by norm_num)
  have hnn : 0 ≤ t / (2 * L) * VR R := by positivity
  unfold eps
  rw [← hEdef]
  by_cases hE1 : E ≤ 1
  · have hE1' : 0 ≤ E := by positivity
    have h1E : 0 ≤ 1 - E := by linarith only [hE1]
    calc (1 - (E + 2 * Real.exp (-(w ^ 2)))) * (t / (2 * L)) * VR R
        = (1 - (E + 2 * Real.exp (-(w ^ 2)))) * (t / (2 * L) * VR R) := by ring
      _ ≤ (1 - E - 2 / t) * (t / (2 * L) * VR R) := by
          apply mul_le_mul_of_nonneg_right _ hnn; linarith only [h2t]
      _ ≤ (1 - E) * ((1 - 2 / t) * (t / (2 * L)) * VR R) := by
          have : (1 - E - 2 / t) ≤ (1 - E) * (1 - 2 / t) := by
            have h : 0 ≤ E * (2 / t) := mul_nonneg (by linarith only [hE1']) (by positivity)
            have h' : (1 - E) * (1 - 2 / t) = 1 - E - 2 / t + E * (2 / t) := by ring
            linarith only [h, h']
          calc (1 - E - 2 / t) * (t / (2 * L) * VR R) ≤ ((1 - E) * (1 - 2 / t)) * (t / (2 * L) * VR R) :=
                mul_le_mul_of_nonneg_right this hnn
            _ = _ := by ring
      _ ≤ (1 - E) * M := mul_le_mul_of_nonneg_left hM' h1E
      _ ≤ _ := hlow
  · have hE1' : 1 < E := lt_of_not_ge hE1
    have : (1 - (E + 2 * Real.exp (-(w ^ 2)))) * (t / (2 * L)) * VR R ≤ 0 := by
      have h0 : 0 ≤ t / (2 * L) * VR R := hnn
      have hneg : 1 - (E + 2 * Real.exp (-(w ^ 2))) ≤ 0 := by
        have := Real.exp_pos (-(w ^ 2)); linarith only [this, hE1']
      calc _ = (1 - (E + 2 * Real.exp (-(w ^ 2)))) * (t / (2 * L) * VR R) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg h0
    exact le_trans this (Nat.cast_nonneg _)

end P245KStep4

namespace P245KStep4

lemma tendsto_Lx : Tendsto Lx atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma ev_x {P : ℝ → Prop} (h : ∀ᶠ L in atTop, P L) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → P (Lx x) :=
  eventually_atTop.1 (tendsto_Lx.eventually h)

lemma log_x_eq {x : ℝ} (hx : 1 < x) : Real.log x = Real.exp (Lx x) := by
  have : 0 < Real.log x := Real.log_pos hx
  unfold Lx; rw [Real.exp_log this]

lemma tendsto_eps (C : ℝ) : Tendsto (fun w : ℝ => eps C w) atTop (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ => Real.exp (-(w / 4))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const (by norm_num)))
  have h2 : Tendsto (fun w : ℝ => 1 / w ^ 2) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).inv_tendsto_atTop (α := ℝ)
    refine this.congr (fun w => ?_)
    simp [one_div]
  have h3 : Tendsto (fun w : ℝ => Real.exp (-(w ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
  have t := ((h1.add h2).const_mul |C|).add (h3.const_mul 2)
  simpa [eps] using t

/-- `W L = log (L ^ 2 + 1)`. -/
noncomputable def W (L : ℝ) : ℝ := Real.log (L ^ 2 + 1)

lemma tendsto_W : Tendsto W atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))

lemma W_sq_le (L : ℝ) (hL : Real.exp 5 ≤ L) : W L ^ 2 ≤ Real.log L ^ 3 := by
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hv : 5 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ L := by
    have := Real.add_one_le_exp (5 : ℝ); linarith
  have he : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : L ^ 2 + 1 ≤ Real.exp 1 * L ^ 2 := by nlinarith
  have h2 : W L ≤ 1 + 2 * Real.log L := by
    unfold W
    calc Real.log (L ^ 2 + 1) ≤ Real.log (Real.exp 1 * L ^ 2) :=
          Real.log_le_log (by positivity) h1
      _ = 1 + 2 * Real.log L := by
          rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]; norm_num
  have h3 : 0 ≤ W L := Real.log_nonneg (by nlinarith)
  calc W L ^ 2 ≤ (1 + 2 * Real.log L) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ ≤ Real.log L ^ 3 := by nlinarith [sq_nonneg (Real.log L)]

lemma log_cube_le (L : ℝ) (hL : 1 ≤ L) : Real.log L ^ 3 ≤ 27 * L := by
  have hL0 : 0 < L := by linarith
  have h := Real.log_le_rpow_div hL0.le (show (0:ℝ) < 1 / 3 by norm_num)
  have h0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h2 : Real.log L ≤ 3 * L ^ (1 / 3 : ℝ) := by
    have : L ^ (1 / 3 : ℝ) / (1 / 3) = 3 * L ^ (1 / 3 : ℝ) := by ring
    linarith
  calc Real.log L ^ 3 ≤ (3 * L ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ h0 h2 3
    _ = 27 * (L ^ (1 / 3 : ℝ)) ^ 3 := by ring
    _ = 27 * L := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num

end P245KStep4

open P245KStep4 in
open Classical in
theorem solution :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ R : Finset ℕ, R ⊆ primesIcc5 (y1 x) →
      -1 + (1 / 2) * VR R * (1 - η x) * (Lx x - 3 * Real.log (Lx x) - 3 * Real.log (Real.log (Lx x))) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 : ℝ) / p := by
  obtain ⟨Λ, C, hpt⟩ := pointwise
  have htw : Tendsto (fun L : ℝ => eps C (W L)) atTop (𝓝 0) := (tendsto_eps C).comp tendsto_W
  refine ⟨fun x => eps C (W (Lx x)), htw.comp tendsto_Lx, ?_⟩
  have hev : ∀ᶠ L : ℝ in atTop, Real.exp 5 ≤ L ∧ Λ ≤ W L ∧ eps C (W L) < 1 ∧
      Real.log L ^ 3 ≤ Real.exp L / L ^ 3 := by
    refine (eventually_ge_atTop (Real.exp 5)).and ?_
    refine (tendsto_W.eventually_ge_atTop Λ).and ?_
    refine (htw.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).and ?_
    have h4 : Tendsto (fun L : ℝ => Real.exp L / L ^ 4) atTop atTop := Real.tendsto_exp_div_pow_atTop 4
    filter_upwards [h4.eventually_ge_atTop 27, eventually_ge_atTop (1 : ℝ)] with L hL h1
    have hL0 : 0 < L := by linarith
    have hL4 : 0 < L ^ 4 := by positivity
    have : 27 * L ^ 4 ≤ Real.exp L := by rwa [le_div_iff₀ hL4] at hL
    calc Real.log L ^ 3 ≤ 27 * L := log_cube_le L h1
      _ ≤ Real.exp L / L ^ 3 := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨x₁, hx₁⟩ := ev_x hev
  refine ⟨max x₁ (Real.exp (Real.exp (Real.exp 5))), fun x hx R hR => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : Real.exp (Real.exp (Real.exp 5)) ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hL5, hΛW, hη1, hTt⟩ := hx₁ x hx1
  have hxpos : 1 < x := by
    have : (1:ℝ) < Real.exp (Real.exp (Real.exp 5)) := Real.one_lt_exp_iff.2 (Real.exp_pos _)
    linarith
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x = Real.exp (Lx x) := log_x_eq hxpos
  set L := Lx x with hLdef
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL5
  have hlogL : 5 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hL5
    rwa [Real.log_exp] at this
  have hL3 : 0 < L ^ 3 := by positivity
  set η := eps C (W L) with hηdef
  -- the quantities t0, T1
  have ht0 : t0 x = Real.exp (Real.log L ^ 3) := rfl
  have hlogt0 : Real.log (t0 x) = Real.log L ^ 3 := by rw [ht0, Real.log_exp]
  have hT1 : T1 x = Real.exp (Real.exp L / L ^ 3) := by
    unfold T1
    rw [Real.rpow_def_of_pos hx0, ← hlogx]
    congr 1; rw [← hLdef]; ring
  have hlogT1 : Real.log (T1 x) = Real.exp L / L ^ 3 := by rw [hT1, Real.log_exp]
  have ht0_3 : 3 ≤ t0 x := by
    have h1 : (0:ℝ) ≤ Real.log L ^ 3 := by positivity
    have h2 : 2 ≤ Real.log L ^ 3 := by nlinarith [sq_nonneg (Real.log L)]
    have := Real.add_one_le_exp (Real.log L ^ 3)
    rw [ht0]; linarith
  have ht0T : t0 x ≤ T1 x := by
    rw [ht0, hT1]; exact Real.exp_le_exp.2 hTt
  have hVR : 0 ≤ VR R := by
    refine VR_nonneg R (fun ℓ hℓ => ?_)
    have := hR hℓ
    unfold primesIcc5 at this
    rw [Finset.mem_filter, Finset.mem_Icc] at this
    exact this.1.1
  have ha : 0 ≤ (1 / 2) * VR R * (1 - η) := by
    have : 0 ≤ 1 - η := by linarith
    positivity
  -- lower bound for the counting function on [t0, T1]
  have hS : ∀ t : ℝ, t0 x ≤ t → t ≤ T1 x →
      (1 / 2) * VR R * (1 - η) * t / Real.log t ≤
        ((@Finset.filter ℕ (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ∀ ℓ ∈ R, ¬ ℓ ∣ p ^ 2 - 1)
          (Classical.decPred _) (Finset.Icc 1 ⌊t⌋₊)).card : ℝ) := by
    intro t ht1 _
    have hwexp : Real.exp (W L) = L ^ 2 + 1 := Real.exp_log (by positivity)
    have hexpw : Real.exp (W L ^ 2) ≤ t := by
      refine le_trans ?_ ht1
      rw [ht0]; exact Real.exp_le_exp.2 (W_sq_le L hL5)
    have hRc : ∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) < Real.exp (W L) := by
      intro ℓ hℓ
      have := hR hℓ
      unfold primesIcc5 at this
      rw [Finset.mem_filter, Finset.mem_Icc] at this
      refine ⟨this.2, this.1.1, ?_⟩
      have h1 : (ℓ : ℝ) ≤ y1 x :=
        (Nat.le_floor_iff (by unfold y1; positivity)).1 this.1.2
      rw [hwexp]; unfold y1 at h1; linarith only [h1]
    have h := hpt (W L) t R hΛW hexpw hRc
    have e : (1 / 2) * VR R * (1 - η) * t / Real.log t = (1 - eps C (W L)) * (t / (2 * Real.log t)) * VR R := by
      rw [hηdef]; ring
    rw [e]
    refine le_trans h ?_
    unfold SR
    exact le_of_eq (by congr)
  have habel := p245f_abel (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ∀ ℓ ∈ R, ¬ ℓ ∣ p ^ 2 - 1)
    (Classical.decPred _) ((1 / 2) * VR R * (1 - η)) (t0 x) (T1 x) ha ht0_3 ht0T hS
  -- the logarithms
  have hlog1 : Real.log (Real.log (T1 x)) = L - 3 * Real.log L := by
    rw [hlogT1, Real.log_div (Real.exp_pos L).ne' hL3.ne', Real.log_exp, Real.log_pow]; norm_num
  have hlog2 : Real.log (Real.log (t0 x)) = 3 * Real.log (Real.log L) := by
    rw [hlogt0, Real.log_pow]; norm_num
  have hsum : ∑ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 : ℝ) / p =
      ∑ k ∈ (@Finset.filter ℕ (fun k : ℕ => (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ∀ ℓ ∈ R, ¬ ℓ ∣ p ^ 2 - 1) k ∧
        t0 x < (k : ℝ)) (fun k => Classical.propDecidable _) (Finset.Icc 1 ⌊T1 x⌋₊)), 1 / (k : ℝ) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Sprime, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, hp, ht, hT, h4, hl⟩
      exact ⟨h1, ⟨hp, h4, hl⟩, ht⟩
    · rintro ⟨h1, ⟨hp, h4, hl⟩, ht⟩
      refine ⟨h1, hp, ht, ?_, h4, hl⟩
      have := h1.2
      calc (p : ℝ) ≤ (⌊T1 x⌋₊ : ℝ) := by exact_mod_cast this
        _ ≤ T1 x := Nat.floor_le (by rw [hT1]; exact (Real.exp_pos _).le)
  rw [hsum]
  have hE : (1 / 2) * VR R * (1 - η) * (Lx x - 3 * Real.log (Lx x) - 3 * Real.log (Real.log (Lx x))) - 1 =
      (1 / 2) * VR R * (1 - η) * (Real.log (Real.log (T1 x)) - Real.log (Real.log (t0 x))) - 1 := by
    rw [hlog1, hlog2]
  have habel' : (1 / 2) * VR R * (1 - η) * (Real.log (Real.log (T1 x)) - Real.log (Real.log (t0 x))) - 1 ≤
      ∑ k ∈ (@Finset.filter ℕ (fun k : ℕ => (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ∀ ℓ ∈ R, ¬ ℓ ∣ p ^ 2 - 1) k ∧
        t0 x < (k : ℝ)) (fun k => Classical.propDecidable _) (Finset.Icc 1 ⌊T1 x⌋₊)), 1 / (k : ℝ) := by
    convert habel using 4
  linarith only [habel', hE]
