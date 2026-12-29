import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_prop_3_1_density
import Theorems.Thm_L2MinusVanishing_thm_1_3_ii_asymptotic
import Theorems.Thm_L2MinusVanishing_lemma_4_4_brun_titchmarsh
import Theorems.Thm_L2MinusVanishing_kappa0_bounds

/-!
Corollary 1.4 from Proposition 3.1 (the identities for `Z` and `V*`), Goal 2 (the asymptotic for `V₁`),
and Lemma 4.4 at `k = 1` (`π(x) < 3x/log x`, hence `π(x; 12, 1) ≤ π(x) = o(V₁(x))`).
-/

open L2MinusVanishing Filter Topology

namespace P245NCor

/-- `G x = log log x / (log log log x)^2`, the exponent of Goal 2. -/
noncomputable abbrev G (x : ℝ) : ℝ := Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2

lemma tendsto_u : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma tendsto_G : Tendsto G atTop atTop := by
  have h0 : Tendsto (fun u : ℝ => Real.log u ^ 2 / (1 * u + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h1 : Tendsto (fun u : ℝ => Real.log u ^ 2 / u) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with u hu
    have : 0 < Real.log u := Real.log_pos hu
    show 0 < Real.log u ^ 2 / u
    positivity
  have h2 : Tendsto (fun u : ℝ => (Real.log u ^ 2 / u)⁻¹) atTop atTop := h1.inv_tendsto_nhdsGT_zero
  have h3 : Tendsto (fun u : ℝ => u / Real.log u ^ 2) atTop atTop := by
    refine h2.congr (fun u => ?_)
    rw [inv_div]
  exact h3.comp tendsto_u

lemma tendsto_aux (c : ℝ) :
    Tendsto (fun x : ℝ => Real.log (Real.log x) - c * G x) atTop atTop := by
  have hlog2 : Tendsto (fun u : ℝ => Real.log u ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  have hc : Tendsto (fun u : ℝ => 1 - c / Real.log u ^ 2) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := c)).div_atTop hlog2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have h := Filter.Tendsto.atTop_mul_pos one_pos tendsto_id hc
  have h' : Tendsto (fun u : ℝ => u - c * (u / Real.log u ^ 2)) atTop atTop := by
    refine h.congr (fun u => ?_)
    simp only [id]; ring
  exact h'.comp tendsto_u

lemma tendsto_exp_negG {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-c * G x)) atTop (𝓝 0) := by
  have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_G.const_mul_atTop hc)
  refine this.congr (fun x => ?_)
  simp [neg_mul]

lemma three_eq (x c g : ℝ) (hx : 1 < x) :
    3 * x / Real.log x =
      3 * Real.exp (c * g - Real.log (Real.log x)) * (x * Real.exp (-c * g)) := by
  have hL : Real.exp (Real.log (Real.log x)) = Real.log x := Real.exp_log (Real.log_pos hx)
  have hLne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.exp_sub, hL, neg_mul, Real.exp_neg]
  field_simp

lemma piAP_one (x : ℝ) : piAP x 1 0 = Nat.primeCounting ⌊x⌋₊ := by
  classical
  unfold piAP
  simp only [Nat.primeCounting, Nat.primeCounting']
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, _⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h2, hp⟩
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp, by simp [Int.modEq_one]⟩

lemma piAP12_le (x : ℝ) : piAP x 12 1 ≤ piAP x 1 0 := by
  classical
  unfold piAP
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, by simp [Int.modEq_one]⟩

/-- Lemma 4.4 at `k = 1`: `π(x) < 3x/log x`. -/
lemma pi_bound (x : ℝ) (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 3 * x / Real.log x ∧ (piAP x 12 1 : ℝ) ≤ 3 * x / Real.log x := by
  have h := lemma_4_4_brun_titchmarsh 1 0 x le_rfl (by simpa using hx) (isCoprime_one_left)
  simp only [Nat.totient_one, Nat.cast_one, one_mul, div_one] at h
  rw [piAP_one] at h
  refine ⟨h.le, le_trans ?_ h.le⟩
  rw [← piAP_one]
  exact_mod_cast piAP12_le x

lemma tendsto_div_log {a : ℝ} : Tendsto (fun x : ℝ => a / Real.log x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

lemma tendsto_div_id {a : ℝ} : Tendsto (fun x : ℝ => a / x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

end P245NCor

open P245NCor in
theorem solution :
    Tendsto (fun x : ℝ => ((Zcount x : ℝ) - x / 6) / x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => ((Vstar x : ℝ) - x / 3) / x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => (x / 6 - (Zcount x : ℝ)) / (V1count x : ℝ)) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x * Real.exp (-(kappa0 / 2 + ε) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) ≤ x / 6 - (Zcount x : ℝ) ∧
        x / 6 - (Zcount x : ℝ) ≤ x * Real.exp (-(kappa0 / 2 - ε) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) := by
  obtain ⟨-, ⟨C1, hC1⟩, ⟨C2, hC2⟩⟩ := prop_3_1_density
  have hκ : 0 < kappa0 := lt_trans (by norm_num) kappa0_bounds.1
  have hGoal := thm_1_3_ii_asymptotic
  -- the exponent c = κ₀/2 + 1 of the lower bound
  have hEinf : Tendsto (fun x : ℝ => Real.exp (Real.log (Real.log x) - (kappa0 / 2 + 1) * G x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_aux _)
  have hEsmall : Tendsto (fun x : ℝ => Real.exp ((kappa0 / 2 + 1) * G x - Real.log (Real.log x))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_aux (kappa0 / 2 + 1))
    refine this.congr (fun x => ?_)
    simp only [Function.comp, neg_sub]
  have hUp : Tendsto (fun x : ℝ => Real.exp (-(kappa0 / 4) * G x)) atTop (𝓝 0) :=
    tendsto_exp_negG (by linarith)
  -- core: for every δ > 0, eventually V₁ > 0, V₁ ≥ E, V₁ ≤ x exp(-(κ₀/4) G), |W - V₁| ≤ δ V₁
  have core : ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
      0 < (V1count x : ℝ) ∧ x * Real.exp (-(kappa0 / 2 + 1) * G x) ≤ (V1count x : ℝ) ∧
        (V1count x : ℝ) ≤ x * Real.exp (-(kappa0 / 4) * G x) ∧
        |(x / 6 - (Zcount x : ℝ)) - (V1count x : ℝ)| ≤ δ * (V1count x : ℝ) := by
    intro δ hδ
    obtain ⟨x₁, hx₁⟩ := hGoal 1 one_pos
    obtain ⟨x₂, hx₂⟩ := hGoal (kappa0 / 4) (by linarith)
    have e2 : ∀ᶠ x : ℝ in atTop, Real.exp ((kappa0 / 2 + 1) * G x - Real.log (Real.log x)) < δ / 6 :=
      (tendsto_order.1 hEsmall).2 _ (by positivity)
    have e3 : ∀ᶠ x : ℝ in atTop, 2 * C1 / δ ≤ Real.exp (Real.log (Real.log x) - (kappa0 / 2 + 1) * G x) :=
      hEinf.eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop (max 3 (max x₁ x₂)), e2, e3] with x hx hx2 hx3
    have hx3' : (3 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hx2' : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hxpos : 0 < x := by linarith
    have hx1' : 1 < x := by linarith
    have hlow := (hx₁ x hx1).1
    have hup := (hx₂ x hx2').2
    have hlow' : x * Real.exp (-(kappa0 / 2 + 1) * G x) ≤ (V1count x : ℝ) := hlow
    have hup' : (V1count x : ℝ) ≤ x * Real.exp (-(kappa0 / 4) * G x) := by
      have : -(kappa0 / 2 - kappa0 / 4) * G x = -(kappa0 / 4) * G x := by ring
      have hup2 : (V1count x : ℝ) ≤ x * Real.exp (-(kappa0 / 2 - kappa0 / 4) * G x) := hup
      rwa [this] at hup2
    have hEpos : 0 < x * Real.exp (-(kappa0 / 2 + 1) * G x) := by positivity
    have hVpos : 0 < (V1count x : ℝ) := lt_of_lt_of_le hEpos hlow'
    refine ⟨hVpos, hlow', hup', ?_⟩
    -- the error term
    obtain ⟨hπ, hπ12⟩ := pi_bound x hx1'
    have hC := hC1 x (by linarith)
    have hπ0 : (0 : ℝ) ≤ (piAP x 12 1 : ℝ) := Nat.cast_nonneg _
    set E := x * Real.exp (-(kappa0 / 2 + 1) * G x) with hE
    have hlogx : x ≤ x := le_rfl
    -- E ≥ exp(u - cG)
    have hEge : Real.exp (Real.log (Real.log x) - (kappa0 / 2 + 1) * G x) ≤ E := by
      rw [Real.exp_sub, hE]
      have hL : Real.exp (Real.log (Real.log x)) = Real.log x := Real.exp_log (Real.log_pos hx1')
      rw [hL, neg_mul, Real.exp_neg]
      have hlx : Real.log x ≤ x := by
        have := Real.log_le_sub_one_of_pos hxpos
        linarith
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hlx (inv_nonneg.mpr (Real.exp_pos _).le)
    have hC1E : C1 ≤ (δ / 2) * E := by
      have h1 : 2 * C1 / δ ≤ E := le_trans hx3 hEge
      rw [div_le_iff₀ hδ] at h1
      linarith
    have hπE : 3 * x / Real.log x ≤ (δ / 2) * E := by
      rw [three_eq x (kappa0 / 2 + 1) (G x) hx1']
      have : 3 * Real.exp ((kappa0 / 2 + 1) * G x - Real.log (Real.log x)) ≤ δ / 2 := by linarith
      exact mul_le_mul_of_nonneg_right this hEpos.le
    have hW : |(x / 6 - (Zcount x : ℝ)) - (V1count x : ℝ)| ≤ (piAP x 12 1 : ℝ) + C1 := by
      have h' := abs_sub_comm ((Zcount x : ℝ)) (x / 6 - (piAP x 12 1 : ℝ) - (V1count x : ℝ))
      rw [abs_le] at hC ⊢
      constructor <;> nlinarith [hC.1, hC.2]
    calc _ ≤ (piAP x 12 1 : ℝ) + C1 := hW
      _ ≤ δ * E := by linarith
      _ ≤ δ * (V1count x : ℝ) := mul_le_mul_of_nonneg_left hlow' hδ.le
  -- the four conjuncts
  have h3 : Tendsto (fun x : ℝ => (x / 6 - (Zcount x : ℝ)) / (V1count x : ℝ)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [core (ε / 2) (half_pos hε)] with x hx
    obtain ⟨hV, -, -, hW⟩ := hx
    have : (x / 6 - (Zcount x : ℝ)) / (V1count x : ℝ) - 1 =
        ((x / 6 - (Zcount x : ℝ)) - (V1count x : ℝ)) / (V1count x : ℝ) := by
      field_simp
    rw [Real.dist_eq, this, abs_div, abs_of_pos hV, div_lt_iff₀ hV]
    nlinarith
  refine ⟨?_, ?_, h3, ?_⟩
  · -- (Z - x/6)/x → 0
    have hb : Tendsto (fun x : ℝ => 2 * Real.exp (-(kappa0 / 4) * G x)) atTop (𝓝 0) := by
      simpa using hUp.const_mul 2
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [core 1 one_pos, eventually_gt_atTop 0] with x hx hx0
    obtain ⟨hV, -, hVup, hW⟩ := hx
    have h1 : |(x / 6 - (Zcount x : ℝ))| ≤ 2 * (V1count x : ℝ) := by
      have := abs_sub_abs_le_abs_sub (x / 6 - (Zcount x : ℝ)) (V1count x : ℝ)
      rw [abs_of_pos hV] at this
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx0, div_le_iff₀ hx0, abs_sub_comm]
    nlinarith
  · -- (V* - x/3)/x → 0
    have hb : Tendsto (fun x : ℝ => 3 / Real.log x + Real.exp (-(kappa0 / 4) * G x) + |C2| / x)
        atTop (𝓝 0) := by
      simpa using ((tendsto_div_log (a := 3)).add hUp).add (tendsto_div_id (a := |C2|))
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [core 1 one_pos, eventually_gt_atTop 3] with x hx hx0
    obtain ⟨hV, -, hVup, hW⟩ := hx
    have hx1 : 1 < x := by linarith
    have hxpos : 0 < x := by linarith
    obtain ⟨hπ, hπ12⟩ := pi_bound x hx1
    have hC := hC2 x hx0.le
    have hπ0 : (0 : ℝ) ≤ (piAP x 12 1 : ℝ) := Nat.cast_nonneg _
    have hπ1 : (0 : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
    have hlogpos : 0 < Real.log x := Real.log_pos hx1
    have hdiv : 3 * x / Real.log x = x * (3 / Real.log x) := by ring
    have hCabs : C2 ≤ |C2| := le_abs_self C2
    rw [abs_le] at hC
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos, abs_le]
    have hfinal : (3 / Real.log x + Real.exp (-(kappa0 / 4) * G x) + |C2| / x) * x =
        x * (3 / Real.log x) + x * Real.exp (-(kappa0 / 4) * G x) + |C2| := by
      field_simp
    rw [hfinal]
    have hneg := abs_nonneg C2
    constructor <;> nlinarith [hC.1, hC.2]
  · -- ε-form of the last conjunct
    intro ε hε
    obtain ⟨x₁, hx₁⟩ := hGoal (ε / 2) (half_pos hε)
    have hG2 : ∀ᶠ x : ℝ in atTop, 2 * Real.log 2 / ε < G x := tendsto_G.eventually_gt_atTop _
    obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp
      ((core (1 / 2) (by norm_num)).and (hG2.and (eventually_gt_atTop 0)))
    refine ⟨max x₁ x₂, fun x hx => ?_⟩
    obtain ⟨⟨hV, -, -, hW⟩, hGx, hxpos⟩ := hx₂ x (le_trans (le_max_right _ _) hx)
    obtain ⟨hlo, hhi⟩ := hx₁ x (le_trans (le_max_left _ _) hx)
    have hb : Real.exp (-(ε / 2) * G x) ≤ 1 / 2 := by
      have h1 : Real.log 2 < ε / 2 * G x := by
        have := (div_lt_iff₀ hε).mp hGx
        nlinarith
      have h2 : -(ε / 2) * G x < -Real.log 2 := by linarith
      have h3 := Real.exp_lt_exp.mpr h2
      rw [Real.exp_neg, Real.exp_log (by norm_num)] at h3
      linarith
    have hb0 : 0 < Real.exp (-(ε / 2) * G x) := Real.exp_pos _
    have e1 : Real.exp (-(kappa0 / 2 + ε) * G x) =
        Real.exp (-(kappa0 / 2 + ε / 2) * G x) * Real.exp (-(ε / 2) * G x) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(kappa0 / 2 - ε / 2) * G x) =
        Real.exp (-(kappa0 / 2 - ε) * G x) * Real.exp (-(ε / 2) * G x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [abs_le] at hW
    have hlo' : x * Real.exp (-(kappa0 / 2 + ε / 2) * G x) ≤ (V1count x : ℝ) := hlo
    have hhi' : (V1count x : ℝ) ≤ x * Real.exp (-(kappa0 / 2 - ε / 2) * G x) := hhi
    have hA : 0 < x * Real.exp (-(kappa0 / 2 + ε / 2) * G x) := by positivity
    have hB : 0 < x * Real.exp (-(kappa0 / 2 - ε) * G x) := by positivity
    have hl1 : x * Real.exp (-(kappa0 / 2 + ε) * G x) ≤
        (x * Real.exp (-(kappa0 / 2 + ε / 2) * G x)) * (1 / 2) := by
      rw [e1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hA.le
    have hl2 : x * Real.exp (-(kappa0 / 2 - ε / 2) * G x) ≤
        (x * Real.exp (-(kappa0 / 2 - ε) * G x)) * (1 / 2) := by
      rw [e2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hB.le
    show x * Real.exp (-(kappa0 / 2 + ε) * G x) ≤ x / 6 - (Zcount x : ℝ) ∧
      x / 6 - (Zcount x : ℝ) ≤ x * Real.exp (-(kappa0 / 2 - ε) * G x)
    constructor <;> nlinarith [hW.1, hW.2]
