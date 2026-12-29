import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_kappa0_bounds
import Theorems.Thm_L2MinusVanishing_lemma_4_5_kappa_limit
import Theorems.Thm_L2MinusVanishing_p245f_abel
import Theorems.Thm_L2MinusVanishing_p245f_s_lower

open L2MinusVanishing Filter Topology

namespace P245FSum

lemma lam_cube (x : ℝ) (h : 0 ≤ Real.log (Real.log x)) : lam x ^ 3 = Real.log (Real.log x) := by
  unfold lam
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num

lemma lam_ge (x Λ : ℝ) (hΛ : 0 ≤ Λ) (hx : Real.exp (Real.exp (Λ ^ 3)) ≤ x) : Λ ≤ lam x := by
  have h1 : Real.exp (Λ ^ 3) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have h2 : Λ ^ 3 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  unfold lam
  calc Λ = (Λ ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

lemma aux1 (l : ℝ) (h : 3 ≤ l) : 9 ≤ l ^ 2 ∧ 9 * l ≤ l ^ 3 ∧ 2 + 2 * l ≤ 4 * l ^ 2 :=
  ⟨by nlinarith, by nlinarith [sq_nonneg l], by nlinarith⟩

lemma arith (c K0 a l : ℝ) (hK0pos : 0 < K0) (hK0c : c < K0) (hal : K0 ≤ a * l ^ 2) (hl3 : 3 ≤ l)
    (hΛK : (4 * K0 + 1) / (K0 - c) ≤ l) :
    c * l ≤ a * (l ^ 3 - Real.log 3 - 2 * Real.log l) - 1 := by
  have hlogl : Real.log l ≤ l := by
    have := Real.log_le_sub_one_of_pos (show 0 < l by linarith); linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_gt_d9
    nlinarith
  obtain ⟨hl2, hlc, hl4⟩ := aux1 l hl3
  have hsmall : Real.log 3 + 2 * Real.log l ≤ 2 + 2 * l := by linarith
  have hR1 : l ^ 3 - 4 * l ^ 2 ≤ l ^ 3 - Real.log 3 - 2 * Real.log l := by linarith
  have hR0 : 0 ≤ l ^ 3 - Real.log 3 - 2 * Real.log l := by linarith
  have hlpos : 0 < l ^ 2 := by positivity
  have h5 : K0 * (l - 4) ≤ a * (l ^ 3 - Real.log 3 - 2 * Real.log l) := by
    have : K0 * (l - 4) * l ^ 2 ≤ a * (l ^ 3 - Real.log 3 - 2 * Real.log l) * l ^ 2 := by
      calc K0 * (l - 4) * l ^ 2 = K0 * (l ^ 3 - 4 * l ^ 2) := by ring
        _ ≤ K0 * (l ^ 3 - Real.log 3 - 2 * Real.log l) := mul_le_mul_of_nonneg_left hR1 hK0pos.le
        _ ≤ (a * l ^ 2) * (l ^ 3 - Real.log 3 - 2 * Real.log l) := mul_le_mul_of_nonneg_right hal hR0
        _ = a * (l ^ 3 - Real.log 3 - 2 * Real.log l) * l ^ 2 := by ring
    exact le_of_mul_le_mul_right this hlpos
  have h6 : 4 * K0 + 1 ≤ (K0 - c) * l := by
    rw [div_le_iff₀ (by linarith)] at hΛK
    linarith
  linarith

lemma al_bound (δ κ K0 V l : ℝ) (hδ1 : δ < 1) (hKK : K0 ≤ (1 - δ) ^ 3 * κ / 2)
    (hVl : (1 - δ) * κ < l ^ 2 * V) : K0 ≤ ((1 - δ) ^ 2 / 2 * V) * l ^ 2 := by
  have h1 : ((1 - δ) ^ 2 / 2 * V) * l ^ 2 = (1 - δ) ^ 2 / 2 * (l ^ 2 * V) := by ring
  rw [h1]
  have h2 : (1 - δ) ^ 2 / 2 * ((1 - δ) * κ) ≤ (1 - δ) ^ 2 / 2 * (l ^ 2 * V) :=
    mul_le_mul_of_nonneg_left hVl.le (by positivity)
  have h3 : (1 - δ) ^ 2 / 2 * ((1 - δ) * κ) = (1 - δ) ^ 3 * κ / 2 := by ring
  linarith

lemma V_nonneg (z : ℝ) : 0 ≤ Vprod z := by
  unfold Vprod
  apply Finset.prod_nonneg
  intro ℓ hℓ
  simp only [Finset.mem_filter] at hℓ
  have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.2.2.1
  have : 2 / ((ℓ : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

open Classical in
lemma sum_step (x δ ΛS : ℝ)
    (hΛS : ∀ w t : ℝ, ΛS ≤ w → Real.exp (w ^ 2) ≤ t →
      (1 - δ) ^ 2 * (t / (2 * Real.log t)) * Vprod (Real.exp w) ≤ (Ssifted t (Real.exp w) : ℝ))
    (hxpos : 0 < x) (hlog1 : 0 < Real.log x) (hlll : 0 ≤ Real.log (Real.log x))
    (hl3 : 3 ≤ lam x) (hlΛ : ΛS ≤ lam x) :
    (1 - δ) ^ 2 / 2 * Vprod (Real.exp (lam x)) * (lam x ^ 3 - Real.log 3 - 2 * Real.log (lam x)) - 1 ≤
      ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p ∈ Qset x), 1 / (p : ℝ) := by
  set l := lam x with hl
  have hcube : l ^ 3 = Real.log (Real.log x) := lam_cube x hlll
  have hlogx : Real.log x = Real.exp (l ^ 3) := by rw [hcube, Real.exp_log hlog1]
  have ht0 : 3 ≤ Real.exp (l ^ 2) := by
    have := Real.add_one_le_exp (l ^ 2); nlinarith
  have hT : Real.exp (l ^ 2) ≤ Tpar x := by
    unfold Tpar
    rw [Real.rpow_def_of_pos hxpos]
    apply Real.exp_le_exp.2
    rw [hlogx]
    have := Real.add_one_le_exp (l ^ 3)
    nlinarith [sq_nonneg l]
  have hBt : Real.exp l < Real.exp (l ^ 2) := Real.exp_lt_exp.2 (by nlinarith)
  set P : ℕ → Prop := fun p => p.Prime ∧ p % 4 = 3 ∧
    ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → (ℓ : ℝ) < Real.exp l → ¬ ℓ ∣ p ^ 2 - 1 with hP
  set a : ℝ := (1 - δ) ^ 2 / 2 * Vprod (Real.exp l) with ha
  have ha0 : 0 ≤ a := by
    rw [ha]; have := V_nonneg (Real.exp l); positivity
  have hS : ∀ t : ℝ, Real.exp (l ^ 2) ≤ t → t ≤ Tpar x →
      a * t / Real.log t ≤ (((Finset.Icc 1 ⌊t⌋₊).filter P).card : ℝ) := by
    intro t ht1 ht2
    have h := hΛS l t hlΛ ht1
    have e : (((Finset.Icc 1 ⌊t⌋₊).filter P).card : ℝ) = (Ssifted t (Real.exp l) : ℝ) := by
      unfold Ssifted
      congr 2
    rw [e]
    have e2 : a * t / Real.log t = (1 - δ) ^ 2 * (t / (2 * Real.log t)) * Vprod (Real.exp l) := by
      rw [ha]; field_simp
    rw [e2]; exact h
  have hab := L2MinusVanishing.p245f_abel P _ a (Real.exp (l ^ 2)) (Tpar x) ha0 ht0 hT hS
  have hsub : ∑ k ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun k : ℕ => P k ∧ Real.exp (l ^ 2) < (k : ℝ)),
      1 / (k : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p ∈ Qset x), 1 / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨hk1, ⟨hp, h4, hℓ⟩, hkt⟩ := hk
      refine ⟨hk1, hp, ?_, ?_, h4, hℓ⟩
      · show Real.exp l < (k : ℝ)
        exact lt_trans hBt hkt
      · exact le_trans (Nat.cast_le.2 hk1.2) (Nat.floor_le (by unfold Tpar; positivity))
    · intro k _ _; positivity
  have hlogT : Real.log (Real.log (Tpar x)) = l ^ 3 - Real.log 3 := by
    unfold Tpar
    rw [Real.log_rpow hxpos, Real.log_mul (by norm_num) hlog1.ne', ← hcube]
    rw [one_div, Real.log_inv]; ring
  have hlogt0 : Real.log (Real.log (Real.exp (l ^ 2))) = 2 * Real.log l := by
    rw [Real.log_exp, Real.log_pow]; norm_num
  rw [hlogT, hlogt0] at hab
  linarith

open Classical in
theorem main (c : ℝ) (hc : c < kappa0 / 2) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    c * lam x ≤ ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p ∈ Qset x), 1 / (p : ℝ) := by
  obtain ⟨hk1, hk2⟩ := L2MinusVanishing.kappa0_bounds
  have hκpos : 0 < kappa0 := by linarith
  by_cases hc0 : c ≤ 0
  · refine ⟨Real.exp 1, fun x hx => ?_⟩
    have h1 : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
    have h2 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg h1
    have h3 : 0 ≤ lam x := Real.rpow_nonneg h2 _
    have h4 : 0 ≤ ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p ∈ Qset x), 1 / (p : ℝ) :=
      Finset.sum_nonneg (fun p _ => by positivity)
    nlinarith
  rw [not_le] at hc0
  set δ : ℝ := (kappa0 - 2 * c) / (6 * kappa0) with hδ
  have hδ0 : 0 < δ := by apply div_pos <;> linarith
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by positivity)]; linarith
  set K0 : ℝ := kappa0 / 4 + c / 2 with hK0
  have hK0c : c < K0 := by linarith
  have hK0pos : 0 < K0 := by linarith
  have hKK : K0 ≤ (1 - δ) ^ 3 * kappa0 / 2 := by
    have h3 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
      have : 0 ≤ δ ^ 2 * (3 - δ) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    have e : 3 * δ * kappa0 / 2 = (kappa0 - 2 * c) / 4 := by rw [hδ]; field_simp; ring
    nlinarith
  have hlimw : Tendsto (fun w : ℝ => w ^ 2 * Vprod (Real.exp w)) atTop (𝓝 kappa0) := by
    have := L2MinusVanishing.lemma_4_5_kappa_limit.comp Real.tendsto_exp_atTop
    refine this.congr (fun w => ?_)
    simp [Function.comp, Real.log_exp]
  have hev : ∀ᶠ w : ℝ in atTop, (1 - δ) * kappa0 < w ^ 2 * Vprod (Real.exp w) :=
    hlimw.eventually (lt_mem_nhds (by nlinarith))
  obtain ⟨ΛV, hΛV⟩ := eventually_atTop.1 hev
  obtain ⟨ΛS, hΛS⟩ := L2MinusVanishing.p245f_s_lower δ hδ0 hδ1
  set Λ : ℝ := max (max ΛV ΛS) (max 3 ((4 * K0 + 1) / (K0 - c))) with hΛ
  have hΛ3 : 3 ≤ Λ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hΛV' : ΛV ≤ Λ := le_trans (le_max_left ΛV ΛS) (le_max_left _ _)
  have hΛS' : ΛS ≤ Λ := le_trans (le_max_right ΛV ΛS) (le_max_left _ _)
  have hΛK : (4 * K0 + 1) / (K0 - c) ≤ Λ := le_trans (le_max_right 3 _) (le_max_right _ _)
  refine ⟨Real.exp (Real.exp (Λ ^ 3)), fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogΛ : Real.exp (Λ ^ 3) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hlog1 : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlogΛ
  have hlll : 0 ≤ Real.log (Real.log x) := by
    have h2 : Λ ^ 3 ≤ Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos _) hlogΛ
      rwa [Real.log_exp] at this
    have : 0 ≤ Λ ^ 3 := by positivity
    linarith
  have hlΛ : Λ ≤ lam x := lam_ge x Λ (by linarith) hx
  have hl3 : 3 ≤ lam x := le_trans hΛ3 hlΛ
  have h1 := sum_step x δ ΛS hΛS hxpos hlog1 hlll hl3 (le_trans hΛS' hlΛ)
  have h2 := al_bound δ kappa0 K0 (Vprod (Real.exp (lam x))) (lam x) hδ1 hKK
    (hΛV (lam x) (le_trans hΛV' hlΛ))
  have h3 := arith c K0 ((1 - δ) ^ 2 / 2 * Vprod (Real.exp (lam x))) (lam x) hK0pos hK0c h2 hl3
    (le_trans hΛK hlΛ)
  linarith

end P245FSum

open P245FSum in
open Classical in
theorem solution (c : ℝ) (hc : c < kappa0 / 2) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    c * lam x ≤ ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p ∈ Qset x), 1 / (p : ℝ) :=
  main c hc
