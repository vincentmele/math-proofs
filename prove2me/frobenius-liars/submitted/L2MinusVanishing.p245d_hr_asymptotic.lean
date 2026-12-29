import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_TaoFivePrimes_mawia_reciprocal_sum_bound

open MeasureTheory

namespace P245DHA

noncomputable def Bc : ℝ :=
  Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))

noncomputable def cc (k : ℕ) : ℝ := if k.Prime then 1 / (k : ℝ) else 0

lemma cc_nonneg (k : ℕ) : 0 ≤ cc k := by
  unfold cc; split_ifs <;> positivity

noncomputable def Pc (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cc k

lemma Pc_eq (t : ℝ) : Pc t = ∑ p ∈ Nat.primesLE ⌊t⌋₊, 1 / (p : ℝ) := by
  rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  rfl

lemma mert (x : ℝ) (hx : 2 ≤ x) :
    |Pc x - Real.log (Real.log x) - Bc| ≤ 4 / Real.log x ^ 3 := by
  rw [Pc_eq]
  exact TaoFivePrimes.mawia_reciprocal_sum_bound x hx

lemma Pc_mono : Monotone Pc := by
  intro s t hst
  unfold Pc
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right (Nat.floor_mono hst)
  · intro i _ _; exact cc_nonneg i

/-- The antiderivative. -/
noncomputable def H (t : ℝ) : ℝ :=
  Real.log t * Real.log (Real.log t) - Real.log t + Bc * Real.log t + 2 * (Real.log t * Real.log t)⁻¹

lemma H_deriv (t : ℝ) (ht : 1 < t) :
    HasDerivAt H (t⁻¹ * (Real.log (Real.log t) + Bc - 4 / Real.log t ^ 3)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlg : 0 < Real.log t := Real.log_pos ht
  have hl : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have hll : HasDerivAt (fun t => Real.log (Real.log t)) (t⁻¹ / Real.log t) t := hl.log hlg.ne'
  have hp : HasDerivAt (fun t => Real.log t * Real.log t) (t⁻¹ * Real.log t + Real.log t * t⁻¹) t :=
    hl.mul hl
  have hi : HasDerivAt (fun t => (Real.log t * Real.log t)⁻¹)
      (-(t⁻¹ * Real.log t + Real.log t * t⁻¹) / (Real.log t * Real.log t) ^ 2) t :=
    hp.inv (by positivity)
  have := (((hl.mul hll).sub hl).add (hl.const_mul Bc)).add (hi.const_mul 2)
  refine (this : HasDerivAt H _ t).congr_deriv ?_
  field_simp
  ring

lemma log127 : (484 / 100 : ℝ) ≤ Real.log 127 := by
  have h1 := Real.log_two_gt_d9
  have h2 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have h3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 127 / 128)
  rw [Real.log_div (by norm_num) (by norm_num), h2] at h3
  have : (127 / 128 : ℝ)⁻¹ = 128 / 127 := by norm_num
  rw [this] at h3
  norm_num at h3 ⊢
  linarith

end P245DHA

open P245DHA in
theorem solution (a b : ℕ) (ha : 128 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p), Real.log p / p ≤
      Real.log b - Real.log a + 9 / 25 := by
  classical
  set A : ℝ := ((a - 1 : ℕ) : ℝ) with hA
  have hA127 : (127 : ℝ) ≤ A := by
    rw [hA]; exact_mod_cast (by omega : 127 ≤ a - 1)
  have hAa : A = (a : ℝ) - 1 := by
    rw [hA, Nat.cast_sub (by omega)]; simp
  have hAb : A ≤ (b : ℝ) := by
    rw [hA]; exact_mod_cast (by omega : a - 1 ≤ b)
  have hA0 : 0 < A := by linarith
  -- Abel summation
  have hdiff : ∀ t ∈ Set.Icc A (b : ℝ), DifferentiableAt ℝ Real.log t := by
    intro t ht
    exact Real.differentiableAt_log (by linarith [ht.1])
  have hint : IntegrableOn (deriv Real.log) (Set.Icc A (b : ℝ)) := by
    have : deriv Real.log = fun x : ℝ => x⁻¹ := funext Real.deriv_log
    rw [this]
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_inv₀.mono (fun t ht => by
      have : (0 : ℝ) < t := by linarith [ht.1]
      exact this.ne')
  have abel := sum_mul_eq_sub_sub_integral_mul' (f := Real.log) cc (n := a - 1) (m := b)
    (by omega) hdiff hint
  have hLHS : ∑ k ∈ Finset.Ioc (a - 1) b, Real.log k * cc k =
      ∑ p ∈ (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p), Real.log p / p := by
    have hset : (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p) =
        (Finset.Ioc (a - 1) b).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp, h3⟩; exact ⟨⟨by omega, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨hp.one_lt.le, h2⟩, hp, by omega⟩
    rw [hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    unfold cc
    split_ifs
    · rw [mul_one_div]
    · simp
  rw [hLHS] at abel
  rw [← hA] at abel
  have hPb : ∑ k ∈ Finset.Icc 0 b, cc k = Pc (b : ℝ) := by unfold Pc; rw [Nat.floor_natCast]
  have hPA : ∑ k ∈ Finset.Icc 0 (a - 1), cc k = Pc A := by unfold Pc; rw [hA, Nat.floor_natCast]
  rw [hPb, hPA] at abel
  have hderiv : ∀ t : ℝ, deriv Real.log t = t⁻¹ := fun t => by rw [Real.deriv_log]
  simp only [hderiv] at abel
  have habel : ∑ p ∈ (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p), Real.log p / p =
      Real.log b * Pc (b : ℝ) - Real.log A * Pc A - ∫ t in A..(b : ℝ), t⁻¹ * Pc t := by
    rw [intervalIntegral.integral_of_le hAb]
    exact abel
  -- bounds at the endpoints and on the integrand
  have hb2 : (2 : ℝ) ≤ b := by linarith
  have hbA : 127 ≤ (b : ℝ) := by linarith
  have hlA : (484 / 100 : ℝ) ≤ Real.log A := log127.trans (Real.log_le_log (by norm_num) hA127)
  have hlb : Real.log A ≤ Real.log b := Real.log_le_log hA0 hAb
  have hlA0 : 0 < Real.log A := by linarith
  have hlb0 : 0 < Real.log b := by linarith
  have hmb := abs_le.1 (mert (b : ℝ) hb2)
  have hmA := abs_le.1 (mert A (by linarith))
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹ * (Real.log (Real.log t) + Bc - 4 / Real.log t ^ 3))
      (Set.uIcc A (b : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le hAb] at ht
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlg : 0 < Real.log t := Real.log_pos ht1
    have hc : ContinuousAt (fun t : ℝ => t⁻¹ * (Real.log (Real.log t) + Bc - 4 / Real.log t ^ 3)) t := by
      apply ContinuousAt.mul (continuousAt_inv₀ ht0)
      apply ContinuousAt.sub
      · exact ContinuousAt.add (ContinuousAt.log (Real.continuousAt_log ht0) hlg.ne') continuousAt_const
      · exact ContinuousAt.div continuousAt_const
          (ContinuousAt.pow (Real.continuousAt_log ht0) 3) (pow_ne_zero 3 hlg.ne')
    exact hc.continuousWithinAt
  have hHb : ∫ t in A..(b : ℝ), t⁻¹ * (Real.log (Real.log t) + Bc - 4 / Real.log t ^ 3) =
      H b - H A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hcont.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hAb] at ht
    exact H_deriv t (by linarith [ht.1])
  have hg : IntervalIntegrable (fun t : ℝ => t⁻¹ * Pc t) MeasureTheory.volume A (b : ℝ) := by
    apply (Pc_mono.intervalIntegrable (μ := MeasureTheory.volume) (a := A) (b := (b : ℝ))).continuousOn_mul
    intro t ht
    rw [Set.uIcc_of_le hAb] at ht
    exact (continuousAt_inv₀ (by linarith [ht.1] : t ≠ 0)).continuousWithinAt
  have hmono : ∫ t in A..(b : ℝ), t⁻¹ * (Real.log (Real.log t) + Bc - 4 / Real.log t ^ 3) ≤
      ∫ t in A..(b : ℝ), t⁻¹ * Pc t := by
    apply intervalIntegral.integral_mono_on hAb hcont.intervalIntegrable hg
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := by linarith [ht.1]
    have := (abs_le.1 (mert t ht2)).1
    have hti : 0 ≤ t⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hti
  have h1 : Real.log b * Pc (b : ℝ) ≤
      Real.log b * (Real.log (Real.log b) + Bc + 4 / Real.log b ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith [hmb.2]) hlb0.le
  have h2 : Real.log A * (Real.log (Real.log A) + Bc - 4 / Real.log A ^ 3) ≤
      Real.log A * Pc A :=
    mul_le_mul_of_nonneg_left (by linarith [hmA.1]) hlA0.le
  have hkey : ∑ p ∈ (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p), Real.log p / p ≤
      Real.log b - Real.log A + 2 / Real.log b ^ 2 + 6 / Real.log A ^ 2 := by
    rw [habel]
    have e : Real.log b * (Real.log (Real.log b) + Bc + 4 / Real.log b ^ 3) -
        Real.log A * (Real.log (Real.log A) + Bc - 4 / Real.log A ^ 3) - (H b - H A) =
        Real.log b - Real.log A + 2 / Real.log b ^ 2 + 6 / Real.log A ^ 2 := by
      unfold H
      field_simp
      ring
    rw [← hHb] at e
    linarith
  -- numerics
  have hq : (484 / 100 : ℝ) ^ 2 ≤ Real.log A ^ 2 := by nlinarith
  have hq2 : (484 / 100 : ℝ) ^ 2 ≤ Real.log b ^ 2 := by nlinarith
  have hc2 : 2 / Real.log b ^ 2 ≤ 2 / (484 / 100 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq2
  have hc6 : 6 / Real.log A ^ 2 ≤ 6 / (484 / 100 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hla : Real.log a ≤ Real.log A + 1 / 127 := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha0 hA0)
    rw [Real.log_div ha0.ne' hA0.ne'] at h
    have : (a : ℝ) / A - 1 ≤ 1 / 127 := by
      rw [div_sub_one hA0.ne']
      have h1 : (a : ℝ) - A = 1 := by linarith [hAa]
      rw [h1]
      exact one_div_le_one_div_of_le (by norm_num) hA127
    linarith
  have hnum : 2 / (484 / 100 : ℝ) ^ 2 + 6 / (484 / 100 : ℝ) ^ 2 + 1 / 127 ≤ 9 / 25 := by norm_num
  linarith
