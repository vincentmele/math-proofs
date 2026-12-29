import Mathlib

lemma p244a_cont_e : Continuous fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

lemma p244a_int_e (s R : ℕ) :
    (∫ θ in (0 : ℝ)..1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) ^ s *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ))) =
      if s = R then 1 else 0 := by
  have hm : ∀ θ : ℝ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) ^ s *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ)) =
      Complex.exp (((s : ℂ) - R) * (2 * Real.pi * Complex.I) * θ) := by
    intro θ
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hm]
  split_ifs with h
  · subst h
    simp
  · have hc : ((s : ℂ) - R) * (2 * Real.pi * Complex.I) ≠ 0 := by
      apply mul_ne_zero
      · exact sub_ne_zero.2 (by exact_mod_cast h)
      · simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (((s : ℂ) - R) * (2 * Real.pi * Complex.I)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I ((s : ℤ) - R)
      push_cast at this
      exact this
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1,
      sub_self, zero_div]

theorem solution (G : Polynomial ℂ) (R : ℕ) :
    (∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ)) *
        G.eval (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)))) = G.coeff R := by
  classical
  have hq : Continuous fun θ : ℝ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (by fun_prop)))
  have hint : ∀ θ : ℝ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ)) *
        G.eval (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))) =
      ∑ i ∈ Finset.range (G.natDegree + 1), G.coeff i *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) ^ i *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ))) := by
    intro θ
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hint]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro i _
    exact (continuous_const.mul ((p244a_cont_e.pow i).mul hq)).intervalIntegrable _ _
  have hterm : ∀ i ∈ Finset.range (G.natDegree + 1),
      (∫ θ in (0 : ℝ)..1, G.coeff i *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) ^ i *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ)))) =
      if i = R then G.coeff R else 0 := by
    intro i _
    rw [intervalIntegral.integral_const_mul, p244a_int_e]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (G.natDegree + 1)) R
    (fun _ => G.coeff R)]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
