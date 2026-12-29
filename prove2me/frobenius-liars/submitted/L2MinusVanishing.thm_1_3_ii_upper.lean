import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_kappa0_bounds
import Theorems.Thm_L2MinusVanishing_lemma_4_1_brun_instance
import Theorems.Thm_L2MinusVanishing_lemma_4_8_key_step
import Theorems.Thm_L2MinusVanishing_p245f_n2_cover
import Theorems.Thm_L2MinusVanishing_p245f_n2_sums
import Theorems.Thm_L2MinusVanishing_p245f_sum_lower

open L2MinusVanishing Filter Topology

namespace P245FUpper

open Classical in
/-- `V₁(x) ≤ N₁ + N₂` (Lemma 4.8 and the definition of `𝒬`). -/
lemma split_count (x : ℝ) (hx : ∀ n p : ℕ, 1 < n → ¬ n.Prime → n % 12 = 1 → L2minus n ≠ 0 →
      p ∈ Qset x → p ∣ n → ∃ ℓ : ℕ, ℓ.Prime ∧ Bpar x ≤ ℓ ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1)
    (S1 : Finset ℕ)
    (hS1 : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (∀ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p ∈ Qset x), ¬ p ∣ n) → n ∈ S1) :
    V1count x ≤ S1.card +
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ p ℓ : ℕ, p ∈ Qset x ∧ ℓ.Prime ∧ Bpar x ≤ ℓ ∧
        p ∣ n ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1)).card := by
  unfold V1count
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro n hn
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := Finset.mem_filter.1 hn
  apply Finset.mem_union.2
  by_cases h : ∀ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p ∈ Qset x), ¬ p ∣ n
  · exact Or.inl (hS1 n hn1 h)
  · obtain ⟨p, hp, hpn⟩ : ∃ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p ∈ Qset x), p ∣ n := by
      by_contra hcon
      exact h (fun p hp hpn => hcon ⟨p, hp, hpn⟩)
    have hpQ : p ∈ Qset x := (Finset.mem_filter.1 hp).2
    obtain ⟨ℓ, hℓ, hBℓ, hℓn, hℓp⟩ := hx n p hn2 hn3 hn4 hn5 hpQ hpn
    exact Or.inr (Finset.mem_filter.2 ⟨hn1, p, ℓ, hpQ, hℓ, hBℓ, hpn, hℓn, hℓp⟩)

lemma prod_le_exp (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 1 ≤ p) :
    ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ≤ Real.exp (-∑ p ∈ Q, 1 / (p : ℝ)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast hQ p hp
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
    linarith
  · intro p hp
    have := Real.add_one_le_exp (-(1 / (p : ℝ)))
    linarith

open Classical in
theorem upper_c (c : ℝ) (h9 : 9 / 10 ≤ c) (hc : c < kappa0 / 2) :
    ∃ C x₀ : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x →
      (V1count x : ℝ) ≤ C * x * Real.exp (-c * Real.log (Real.log x) ^ (1 / 3 : ℝ)) := by
  obtain ⟨hk1, hk2⟩ := L2MinusVanishing.kappa0_bounds
  have hc1 : c < 1 := by linarith
  obtain ⟨x2, hx2⟩ := L2MinusVanishing.p245f_n2_sums c (by linarith) hc1
  obtain ⟨x3, hx3⟩ := L2MinusVanishing.p245f_sum_lower c hc
  obtain ⟨x4, hx4⟩ := L2MinusVanishing.lemma_4_8_key_step
  obtain ⟨B5, hB5⟩ := L2MinusVanishing.lemma_4_1_brun_instance
  refine ⟨|B5| + 1, max (max x2 x3) (max x4 (Real.exp 1)), by positivity, fun x hx => ?_⟩
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx4' : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.2 one_pos) hxe
  have hlog1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxe; rwa [Real.log_exp] at this
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hl0 : 0 ≤ lam x := Real.rpow_nonneg hll _
  set Q := (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p ∈ Qset x) with hQ
  -- N₁
  have hQprop : ∀ p ∈ Q, p.Prime ∧ (p : ℝ) < x := by
    intro p hp
    obtain ⟨hp1, hpQ⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpp, -, hpT, -⟩ := hpQ
    refine ⟨hpp, lt_of_le_of_lt hpT ?_⟩
    unfold Tpar
    calc x ^ (1 / 3 : ℝ) < x ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have h41 := hB5 x Q hx1.le hQprop
  set S1 := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ Q, ¬ p ∣ n) with hS1
  have hprod := prod_le_exp Q (fun p hp => (hQprop p hp).1.one_lt.le)
  have hsum := hx3 x hx3'
  have hxp : 0 < x := by linarith
  have hN1 : (S1.card : ℝ) ≤ |B5| * x * Real.exp (-c * lam x) := by
    refine le_trans h41 ?_
    have h1 : 0 ≤ ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hQprop p hp).1.one_lt.le
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
      linarith
    have h2 : B5 * x * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ≤ |B5| * x * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ h1
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hxp.le
    have h3 : Real.exp (-∑ p ∈ Q, 1 / (p : ℝ)) ≤ Real.exp (-c * lam x) :=
      Real.exp_le_exp.2 (by linarith)
    calc B5 * x * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ≤ |B5| * x * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := h2
      _ ≤ |B5| * x * Real.exp (-∑ p ∈ Q, 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ |B5| * x * Real.exp (-c * lam x) := mul_le_mul_of_nonneg_left h3 (by positivity)
  -- N₂
  have hN2 := le_trans (L2MinusVanishing.p245f_n2_cover x hx1.le) (hx2 x hx2')
  -- the split
  have hsplit := split_count x (hx4 x hx4') S1 (by
    intro n hn h
    exact Finset.mem_filter.2 ⟨hn, h⟩)
  have hsplitR : (V1count x : ℝ) ≤ (S1.card : ℝ) + (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ =>
      ∃ p ℓ : ℕ, p ∈ Qset x ∧ ℓ.Prime ∧ Bpar x ≤ ℓ ∧ p ∣ n ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1)).card : ℝ) := by
    exact_mod_cast hsplit
  have : (V1count x : ℝ) ≤ (|B5| + 1) * x * Real.exp (-c * lam x) := by
    nlinarith
  exact this

end P245FUpper

open P245FUpper in
theorem solution :
    (∀ c : ℝ, c < kappa0 / 2 → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (V1count x : ℝ) ≤ C * x * Real.exp (-c * Real.log (Real.log x) ^ (1 / 3 : ℝ))) ∧
    (∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (V1count x : ℝ) ≤ C * x * Real.exp (-(9 / 10) * Real.log (Real.log x) ^ (1 / 3 : ℝ))) := by
  obtain ⟨hk1, hk2⟩ := L2MinusVanishing.kappa0_bounds
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨C, x₀, hC, h⟩ := upper_c (max c (9 / 10)) (le_max_right _ _)
      (max_lt hc (by linarith))
    refine ⟨C, max x₀ (Real.exp 1), fun x hx => ?_⟩
    have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
    have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx1 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
    have hlog1 : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hxe; rwa [Real.log_exp] at this
    have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
    have hl0 : 0 ≤ Real.log (Real.log x) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hll _
    refine le_trans (h x hx0) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    have : c ≤ max c (9 / 10) := le_max_left _ _
    nlinarith
  · obtain ⟨C, x₀, -, h⟩ := upper_c (9 / 10) le_rfl (by linarith)
    exact ⟨C, x₀, h⟩
