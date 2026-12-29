/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245f_abel`, Prove2Me theorem 4c07ff4c-1549-5082-ae5e-f0ea06447e36
  https://prove2.me/theorems/4c07ff4c-1549-5082-ae5e-f0ea06447e36
Submission f8149ecd-6428-4885-969c-ae9f45d282cc by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245f_abel`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open Finset MeasureTheory

namespace P245FAbel

private lemma int_loglog (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, 1 / (t * Real.log t) = Real.log (Real.log b) - Real.log (Real.log a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have h0 : t ≠ 0 := by linarith
    have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log h0)) (mul_ne_zero h0 hl)
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t => Real.log (Real.log t)) (1 / (t * Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have h0 : t ≠ 0 := by linarith
    have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have := (Real.hasDerivAt_log h0).log hl
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]

private lemma sum_c (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ∑ k ∈ Icc 0 N, (if 0 < k ∧ P k then (1 : ℝ) else 0) = (((Icc 1 N).filter P).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, h2⟩, h3, h4⟩; exact ⟨⟨h3, h2⟩, h4⟩
  · rintro ⟨⟨h1, h2⟩, h4⟩; exact ⟨⟨Nat.zero_le _, h2⟩, h1, h4⟩

private theorem main (P : ℕ → Prop) (dP : DecidablePred P) (a t₀ T : ℝ) (ha : 0 ≤ a) (h3 : 3 ≤ t₀)
    (hT : t₀ ≤ T)
    (hS : ∀ t : ℝ, t₀ ≤ t → t ≤ T → a * t / Real.log t ≤ (((Finset.Icc 1 ⌊t⌋₊).filter P).card : ℝ)) :
    a * (Real.log (Real.log T) - Real.log (Real.log t₀)) - 1 ≤
      ∑ k ∈ (Finset.Icc 1 ⌊T⌋₊).filter (fun k : ℕ => P k ∧ t₀ < (k : ℝ)), 1 / (k : ℝ) := by
  classical
  set c : ℕ → ℝ := fun k => if 0 < k ∧ P k then 1 else 0 with hc
  set Sf : ℝ → ℝ := fun t => ∑ k ∈ Icc 0 ⌊t⌋₊, c k with hSf
  have hSc : ∀ t, Sf t = (((Icc 1 ⌊t⌋₊).filter P).card : ℝ) := fun t => sum_c P _
  have ht0 : 0 < t₀ := by linarith
  have hnz : ∀ t ∈ Set.Icc t₀ T, t ≠ 0 := fun t ht => by have := ht.1; intro h; linarith
  have hf_diff : ∀ t ∈ Set.Icc t₀ T, DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t :=
    fun t ht => differentiableAt_inv (hnz t ht)
  have hder : ∀ t ∈ Set.Icc t₀ T, deriv (fun t : ℝ => t⁻¹) t = -(t ^ 2)⁻¹ := fun t ht =>
    (hasDerivAt_inv (hnz t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc t₀ T) := by
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro t ht; exact pow_ne_zero 2 (hnz t ht)
  have hf_int : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc t₀ T) :=
    (hcont.integrableOn_Icc).congr_fun (fun t ht => (hder t ht).symm) measurableSet_Icc
  have key := sum_mul_eq_sub_sub_integral_mul c (f := fun t : ℝ => t⁻¹) ht0.le hT hf_diff hf_int
  -- the integral
  have hint_eq : ∫ t in Set.Ioc t₀ T, deriv (fun t : ℝ => t⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc t₀ T, (t ^ 2)⁻¹ * Sf t := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [hder t (Set.Ioc_subset_Icc_self ht)]
    ring
  rw [hint_eq] at key
  -- monotonicity and integrability of Sf
  have hmono : Monotone Sf := by
    intro u v huv
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, le_trans hk.2 (Nat.floor_le_floor huv)⟩
    · intro k _ _
      simp only [hc]; split_ifs <;> norm_num
  have hint1 : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ * Sf t) MeasureTheory.volume t₀ T := by
    have h1 : IntervalIntegrable Sf MeasureTheory.volume t₀ T := hmono.intervalIntegrable
    have h2 : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc t₀ T) := by
      rw [Set.uIcc_of_le hT]
      apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
      intro t ht; exact pow_ne_zero 2 (hnz t ht)
    exact h1.continuousOn_mul h2
  have hint1' : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ * Sf t) (Set.Ioc t₀ T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hint1
  have hint2 : IntegrableOn (fun t : ℝ => a * (1 / (t * Real.log t))) (Set.Ioc t₀ T) := by
    have : ContinuousOn (fun t : ℝ => a * (1 / (t * Real.log t))) (Set.Icc t₀ T) := by
      intro t ht
      have ht1 : 1 < t := by have := ht.1; linarith
      have h0 : t ≠ 0 := by linarith
      have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      apply ContinuousAt.continuousWithinAt
      exact continuousAt_const.mul (continuousAt_const.div (continuousAt_id.mul
        (Real.continuousAt_log h0)) (mul_ne_zero h0 hl))
    exact (this.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint3 : a * (Real.log (Real.log T) - Real.log (Real.log t₀)) ≤
      ∫ t in Set.Ioc t₀ T, (t ^ 2)⁻¹ * Sf t := by
    rw [← int_loglog t₀ T (by linarith) hT, ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_mono_on hint2 hint1' measurableSet_Ioc
    intro t ht
    have ht1 : 1 < t := by have := ht.1; linarith
    have hl : 0 < Real.log t := Real.log_pos ht1
    have hp : 0 < t := by linarith
    rw [hSc]
    have := hS t ht.1.le ht.2
    have e : a * (1 / (t * Real.log t)) = (t ^ 2)⁻¹ * (a * t / Real.log t) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  -- the boundary terms
  have hbT : 0 ≤ T⁻¹ * ∑ k ∈ Icc 0 ⌊T⌋₊, c k := by
    apply mul_nonneg (inv_nonneg.2 (by linarith))
    apply Finset.sum_nonneg
    intro k _; simp only [hc]; split_ifs <;> norm_num
  have hb0 : t₀⁻¹ * ∑ k ∈ Icc 0 ⌊t₀⌋₊, c k ≤ 1 := by
    have h1 : Sf t₀ = (((Icc 1 ⌊t₀⌋₊).filter P).card : ℝ) := hSc t₀
    have h2 : (((Icc 1 ⌊t₀⌋₊).filter P).card : ℝ) ≤ t₀ := by
      have := Finset.card_filter_le (Icc 1 ⌊t₀⌋₊) P
      rw [Nat.card_Icc] at this
      have h3 : ((((Icc 1 ⌊t₀⌋₊).filter P).card : ℕ) : ℝ) ≤ (⌊t₀⌋₊ : ℝ) := by
        exact_mod_cast (by omega : ((Icc 1 ⌊t₀⌋₊).filter P).card ≤ ⌊t₀⌋₊)
      exact le_trans h3 (Nat.floor_le ht0.le)
    have : ∑ k ∈ Icc 0 ⌊t₀⌋₊, c k = Sf t₀ := rfl
    rw [this, h1, inv_mul_le_iff₀ ht0]
    linarith
  -- the sum
  have hsum : ∑ k ∈ (Finset.Icc 1 ⌊T⌋₊).filter (fun k : ℕ => P k ∧ t₀ < (k : ℝ)), 1 / (k : ℝ) =
      ∑ k ∈ Ioc ⌊t₀⌋₊ ⌊T⌋₊, (k : ℝ)⁻¹ * c k := by
    rw [Finset.sum_filter]
    have e1 : ∑ k ∈ Ioc ⌊t₀⌋₊ ⌊T⌋₊, (k : ℝ)⁻¹ * c k =
        ∑ k ∈ Ioc ⌊t₀⌋₊ ⌊T⌋₊, (if P k ∧ t₀ < (k : ℝ) then 1 / (k : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := (Finset.mem_Ioc.1 hk).1
      have hk0 : 0 < k := by omega
      have hk2 : t₀ < (k : ℝ) := (Nat.floor_lt ht0.le).1 hk'
      simp only [hc, hk0, hk2, true_and, and_true, one_div]
      split_ifs <;> simp
    rw [e1]
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
      exact ⟨by omega, hk.2⟩
    · intro k hk hk'
      rw [if_neg]
      intro h
      apply hk'
      exact Finset.mem_Ioc.2 ⟨(Nat.floor_lt ht0.le).2 h.2, (Finset.mem_Icc.1 hk).2⟩
  rw [hsum]
  linarith [key, hbT, hb0, hint3]

end P245FAbel

open P245FAbel in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245f_abel (P : ℕ → Prop) (dP : DecidablePred P) (a t₀ T : ℝ) (ha : 0 ≤ a) (h3 : 3 ≤ t₀)
    (hT : t₀ ≤ T)
    (hS : ∀ t : ℝ, t₀ ≤ t → t ≤ T → a * t / Real.log t ≤ (((Finset.Icc 1 ⌊t⌋₊).filter P).card : ℝ)) :
    a * (Real.log (Real.log T) - Real.log (Real.log t₀)) - 1 ≤
      ∑ k ∈ (Finset.Icc 1 ⌊T⌋₊).filter (fun k : ℕ => P k ∧ t₀ < (k : ℝ)), 1 / (k : ℝ) :=
  main P dP a t₀ T ha h3 hT hS
