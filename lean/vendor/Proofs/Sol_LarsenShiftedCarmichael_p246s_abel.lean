/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246s_abel`, Prove2Me theorem b5ff6a62-5c1b-5be3-b915-98021547a9e1
  https://prove2.me/theorems/b5ff6a62-5c1b-5be3-b915-98021547a9e1
Submission 71c732ca-3e64-41b1-9b14-1f10c187be76 by vincentmele,
  submitted 2026-12-29 23:19 UTC, accepted 2026-12-29 23:20 UTC.
Statement by vincentmele, published 2026-12-29 23:11 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_abel`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace S6Abel

private lemma deriv_inv_eq : deriv (fun t : ℝ => t⁻¹) = fun t => -(t ^ 2)⁻¹ := by
  funext t; exact deriv_inv

private lemma cont_kernel (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div continuousOn_const
  · apply ContinuousOn.mul continuousOn_id
    apply ContinuousOn.pow
    exact Real.continuousOn_log.mono (fun s hs => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hs.1])
  · intro s hs
    have h1 : 0 < Real.log s := Real.log_pos (by linarith [hs.1])
    have h2 : 0 < s := by linarith [hs.1]
    positivity

/-- `∫_a^b dt/(t log² t) = 1/log a - 1/log b`. -/
private lemma integral_kernel (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / (t * Real.log t ^ 2) = 1 / Real.log a - 1 / Real.log b := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => -(Real.log t)⁻¹) (1 / (x * Real.log x ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hlx : Real.log x ≠ 0 := (Real.log_pos (by linarith [hx.1])).ne'
    have h1 : HasDerivAt (fun t => -(Real.log t)⁻¹) (-(-x⁻¹ / Real.log x ^ 2)) x :=
      ((Real.hasDerivAt_log hx0.ne').inv hlx).neg
    refine h1.congr_deriv ?_
    rw [neg_div, neg_neg, div_eq_mul_inv, one_div, mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (cont_kernel a b ha hab).intervalIntegrable]
  ring

end S6Abel

open S6Abel in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_abel (c : ℕ → ℝ) (C : ℝ)
    (hc : ∀ t : ℝ, 2 ≤ t → |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤ C * t / Real.log t ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      |∑ k ∈ Finset.Ioc ⌊z₁⌋₊ ⌊z₂⌋₊, c k / k| ≤ K / Real.log z₁ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by
    have h := hc 2 le_rfl
    have h0 : 0 ≤ C * 2 / Real.log 2 ^ 2 := (abs_nonneg _).trans h
    by_contra hneg; push_neg at hneg
    have : C * 2 / Real.log 2 ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  refine ⟨2 * C / Real.log 2 + C, by positivity, ?_⟩
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hl2a : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) ha
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro t ht; exact differentiableAt_inv (by linarith [ht.1])
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) := by
    rw [deriv_inv_eq]
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuousOn_pow 2)
    intro t ht
    have : 0 < t := by linarith [ht.1]
    positivity
  have habel := sum_mul_eq_sub_sub_integral_mul c ha0.le hab hdiff hint
  have hsum : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k / k =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ((k : ℝ))⁻¹ * c k := by
    apply Finset.sum_congr rfl; intro k _; rw [div_eq_inv_mul]
  rw [hsum, habel]
  -- the boundary terms
  have hbd : ∀ y : ℝ, a ≤ y → |y⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, c k| ≤
      C / Real.log a / Real.log 2 := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    have hlay : Real.log a ≤ Real.log y := Real.log_le_log ha0 hy
    rw [abs_mul, abs_inv, abs_of_pos hy0]
    calc y⁻¹ * |∑ k ∈ Finset.Icc 0 ⌊y⌋₊, c k| ≤ y⁻¹ * (C * y / Real.log y ^ 2) :=
          mul_le_mul_of_nonneg_left (hc y (by linarith)) (by positivity)
      _ = C / Real.log y ^ 2 := by field_simp
      _ ≤ C / (Real.log a * Real.log 2) := by
          apply div_le_div_of_nonneg_left hC (by positivity)
          rw [sq]; exact mul_le_mul hlay (by linarith) hl2.le hly.le
      _ = C / Real.log a / Real.log 2 := by rw [div_div]
  have h1 := hbd b hab
  have h2 := hbd a le_rfl
  -- the integral
  have hint2 : |∫ t in Set.Ioc a b, deriv (fun t : ℝ => t⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤
      C / Real.log a := by
    rw [← intervalIntegral.integral_of_le hab]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hab
      (f := fun t => deriv (fun t : ℝ => t⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      (g := fun t => C * (1 / (t * Real.log t ^ 2)))
      (Filter.Eventually.of_forall (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        rw [deriv_inv, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity)]
        calc (t ^ 2)⁻¹ * |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤ (t ^ 2)⁻¹ * (C * t / Real.log t ^ 2) :=
              mul_le_mul_of_nonneg_left (hc t (by linarith [ht.1])) (by positivity)
          _ = C * (1 / (t * Real.log t ^ 2)) := by field_simp))
      (((cont_kernel a b ha hab).intervalIntegrable).const_mul C)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_kernel a b ha hab] at hle
    have hlb0 : 0 < Real.log b := lt_of_lt_of_le hla hlb
    have : C * (1 / Real.log a - 1 / Real.log b) ≤ C / Real.log a := by
      have : 0 ≤ C * (1 / Real.log b) := by positivity
      linarith [show C * (1 / Real.log a - 1 / Real.log b) = C / Real.log a - C * (1 / Real.log b) by ring]
    linarith
  have e : (2 * C / Real.log 2 + C) / Real.log a =
      C / Real.log a / Real.log 2 + C / Real.log a / Real.log 2 + C / Real.log a := by
    field_simp; ring
  rw [e]
  rw [abs_le] at h1 h2 hint2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hint2.1, hint2.2]
