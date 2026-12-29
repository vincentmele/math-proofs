/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245j_abel_upper`, Prove2Me theorem b7c50742-a7bd-591d-bbac-a6e9784d6a4f
  https://prove2.me/theorems/b7c50742-a7bd-591d-bbac-a6e9784d6a4f
Submission 622f55d9-fb10-409f-a89b-17458e48d326 by vincentmele,
  submitted 2026-12-27 03:15 UTC, accepted 2026-12-27 03:17 UTC.
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245j_abel_upper`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245j_abel_upper (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K a v : ℝ) (hK : 0 ≤ K) (ha : 3 ≤ a)
    (hav : a ≤ v)
    (hcF : ∀ t : ℝ, a ≤ t → t ≤ v → ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k ≤ K * t / Real.log t) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊v⌋₊, c k / (k : ℝ) ≤
      K / Real.log v + K * (Real.log (Real.log v) - Real.log (Real.log a)) := by
  have ha0 : 0 < a := by linarith
  have hf_diff : ∀ t ∈ Set.Icc a v, DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro t ht
    exact (differentiableAt_inv (by linarith [ht.1]))
  have hderiv : ∀ t ∈ Set.Icc a v, deriv (fun t : ℝ => t⁻¹) t = -(t ^ 2)⁻¹ := by
    intro t ht
    rw [deriv_inv]
  have hf_int : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a v) := by
    have : MeasureTheory.IntegrableOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc a v) := by
      apply ContinuousOn.integrableOn_Icc
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      exact (((continuousAt_id.pow 2).inv₀ this).neg).continuousWithinAt
    refine this.congr_fun (fun t ht => ?_) measurableSet_Icc
    exact (deriv_inv (x := t)).symm
  have habel := sum_mul_eq_sub_sub_integral_mul c ha0.le hav hf_diff hf_int
  have hsum : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊v⌋₊, c k / (k : ℝ) =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊v⌋₊, (fun t : ℝ => t⁻¹) k * c k := by
    apply Finset.sum_congr rfl; intro k hk; simp [div_eq_inv_mul]
  rw [hsum, habel]
  have hv0 : 0 < v := by linarith
  have hCv : v⁻¹ * (∑ k ∈ Finset.Icc 0 ⌊v⌋₊, c k) ≤ K / Real.log v := by
    have := hcF v hav le_rfl
    have hlv : 0 < Real.log v := Real.log_pos (by linarith)
    calc v⁻¹ * (∑ k ∈ Finset.Icc 0 ⌊v⌋₊, c k) ≤ v⁻¹ * (K * v / Real.log v) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = K / Real.log v := by field_simp
  have hCa : 0 ≤ a⁻¹ * (∑ k ∈ Finset.Icc 0 ⌊a⌋₊, c k) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => hc k))
  have hint_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => deriv (fun t : ℝ => t⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Ioc a v) :=
    ((integrableOn_mul_sum_Icc c ha0.le hf_int : MeasureTheory.IntegrableOn _ (Set.Icc a v))).mono_set
      Set.Ioc_subset_Icc_self
  have hint_eq : ∫ t in Set.Ioc a v, deriv (fun t : ℝ => t⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
      = -∫ t in Set.Ioc a v, (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    show deriv (fun t : ℝ => t⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -((t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
    rw [deriv_inv]; ring
  have hint2 : MeasureTheory.IntegrableOn
      (fun t : ℝ => (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Ioc a v) := by
    have := hint_int.neg
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioc
    show -(deriv (fun t : ℝ => t⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
    rw [deriv_inv]; ring
  have hrhs_int : MeasureTheory.IntegrableOn (fun t : ℝ => K * (t * Real.log t)⁻¹) (Set.Ioc a v) := by
    apply MeasureTheory.IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hc1 : ContinuousAt Real.log t := Real.continuousAt_log ht0
    exact ((continuousAt_const.mul ((continuousAt_id.mul hc1).inv₀ (mul_ne_zero ht0 hl)))).continuousWithinAt
  have hbound : ∫ t in Set.Ioc a v, (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k ≤
      ∫ t in Set.Ioc a v, K * (t * Real.log t)⁻¹ := by
    apply MeasureTheory.setIntegral_mono_on hint2 hrhs_int measurableSet_Ioc
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hl : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have := hcF t ht.1.le ht.2
    calc (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k ≤ (t ^ 2)⁻¹ * (K * t / Real.log t) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = K * (t * Real.log t)⁻¹ := by field_simp
  -- FTC
  have hFTC : ∫ t in a..v, K * (t * Real.log t)⁻¹ =
      K * (Real.log (Real.log v) - Real.log (Real.log a)) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => K * Real.log (Real.log t)) (f' := fun t : ℝ => K * (t * Real.log t)⁻¹)
      (a := a) (b := v) (fun t ht => by
        rw [Set.uIcc_of_le hav] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
        have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
        have h2 := (h1.log hl).const_mul K
        refine h2.congr_deriv ?_
        field_simp)
      (by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hav]; exact hrhs_int)
    rw [this]; ring
  rw [intervalIntegral.integral_of_le hav] at hFTC
  rw [hint_eq]
  linarith
