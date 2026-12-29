import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_hr_eq_3_2

open ArithmeticFunction Finset

namespace P245E41R

lemma exp_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Real.exp t - 1 ≤ Real.exp 1 * t := by
  have h1 := Real.add_one_le_exp (-t)
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht1
  have h4 : 0 < Real.exp t := Real.exp_pos t
  nlinarith

/-- Σ over the divisors of a squarefree product of primes of a multiplicative "prime-factor product". -/
lemma sum_divisors_prodPrimeFactors (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (h : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ Q, p).divisors, ∏ p ∈ d.primeFactors, h p = ∏ p ∈ Q, (1 + h p) := by
  have hsq : Squarefree (∏ p ∈ Q, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hQ p hp).squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hQ p hp) (hQ q hq)).2 hpq)
  have hmult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors h
  have key := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_add_of_squarefree hmult hsq
  rw [Nat.primeFactors_prod hQ] at key
  have e1 : ∀ p ∈ Q, (ArithmeticFunction.prodPrimeFactors h) p = h p := by
    intro p hp
    rw [ArithmeticFunction.prodPrimeFactors_apply (hQ p hp).ne_zero, (hQ p hp).primeFactors,
      Finset.prod_singleton]
  have e2 : ∀ d ∈ (∏ p ∈ Q, p).divisors, (ArithmeticFunction.prodPrimeFactors h) d =
      ∏ p ∈ d.primeFactors, h p := by
    intro d hd
    have : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    exact ArithmeticFunction.prodPrimeFactors_apply this
  rw [Finset.prod_congr rfl fun p hp => by rw [e1 p hp]] at key
  rw [key]
  exact Finset.sum_congr rfl fun d hd => (e2 d hd).symm

lemma factor_split {p : ℕ} (hp : p.Prime) (e : ℝ) :
    1 + (p : ℝ) ^ e / ((p : ℝ) - 1) = (1 + 1 / ((p : ℝ) - 1)) * (1 + ((p : ℝ) ^ e - 1) / p) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma sum_log_Q (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (z : ℝ) (hz : 2 ≤ z) (hQz : ∀ p ∈ Q, (p : ℝ) < z) :
    ∑ p ∈ Q, Real.log p / p ≤ Real.log z + 1 := by
  have h := L2MinusVanishing.hr_eq_3_2 2 z le_rfl hz
  have hlog : Real.log (z / 2) ≤ Real.log z := Real.log_le_log (by positivity) (by linarith)
  calc ∑ p ∈ Q, Real.log p / p
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) ≤ (p : ℝ)), Real.log p / (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨(hQ p hp).one_le, Nat.le_floor (hQz p hp).le⟩, hQ p hp, ?_⟩
          exact_mod_cast (hQ p hp).two_le
        · intro p hp _
          simp only [Finset.mem_filter] at hp
          have := hp.2.1.two_le
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))) (by positivity)
    _ ≤ Real.log (z / 2) + 1 := h
    _ ≤ Real.log z + 1 := by linarith

lemma S_lower (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (z y : ℝ) (hz : 2 ≤ z)
    (hQz : ∀ p ∈ Q, (p : ℝ) < z) (hy : z ^ 16 ≤ y) :
    (1 / 2 : ℝ) * ∏ p ∈ Q, (1 + 1 / ((p : ℝ) - 1)) ≤
      ∑ l ∈ (∏ p ∈ Q, p).divisors,
        if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0 := by
  classical
  set P := ∏ p ∈ Q, p with hP
  have hsq : Squarefree P := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hQ p hp).squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hQ p hp) (hQ q hq)).2 hpq)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ε := 1 / Real.log z with hε
  have hε0 : 0 < ε := by positivity
  have hεlz : ε * Real.log z = 1 := by rw [hε]; field_simp
  set T := ∏ p ∈ Q, (1 + 1 / ((p : ℝ) - 1)) with hT
  have hp2 : ∀ p ∈ Q, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hQ p hp).two_le
  have hpos : ∀ p ∈ Q, 0 < 1 / ((p : ℝ) - 1) := fun p hp => by
    have := hp2 p hp; apply one_div_pos.2; linarith
  have hT0 : 0 < T := Finset.prod_pos fun p hp => by have := hpos p hp; linarith
  set f : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) with hf
  set F : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, ((p : ℝ) ^ ε / ((p : ℝ) - 1)) with hF
  have hsumf : ∑ d ∈ P.divisors, f d = T := by
    rw [hT]
    exact sum_divisors_prodPrimeFactors Q hQ (fun p => 1 / ((p : ℝ) - 1))
  have hsumF : ∑ d ∈ P.divisors, F d = ∏ p ∈ Q, (1 + (p : ℝ) ^ ε / ((p : ℝ) - 1)) :=
    sum_divisors_prodPrimeFactors Q hQ (fun p => (p : ℝ) ^ ε / ((p : ℝ) - 1))
  have hf0 : ∀ d, 0 ≤ f d := by
    intro d
    apply Finset.prod_nonneg
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    apply div_nonneg zero_le_one; linarith
  have hF0 : ∀ d, 0 ≤ F d := by
    intro d
    apply Finset.prod_nonneg
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    apply div_nonneg (Real.rpow_nonneg (by linarith) _); linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  set c := y ^ (ε / 2) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hy0 _
  have hc1 : Real.exp 8 ≤ c := by
    have h1 : (z ^ 16) ^ (ε / 2) ≤ y ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hy (by positivity)
    have h2 : (z ^ 16) ^ (ε / 2) = Real.exp 8 := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
      congr 1
      push_cast
      nlinarith [hεlz]
    linarith
  have htail : ∀ d ∈ P.divisors, ¬ ((d : ℝ) ^ 2 ≤ y) → c * f d ≤ F d := by
    intro d hd hnot
    have hdP : d ∣ P := (Nat.mem_divisors.1 hd).1
    have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hdP hsq
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hdsq.ne_zero.bot_lt
    have hFf : F d = f d * (d : ℝ) ^ ε := by
      have e1 : (d : ℝ) ^ ε = ∏ p ∈ d.primeFactors, (p : ℝ) ^ ε := by
        rw [Real.finset_prod_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
        congr 1
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hdsq]
        push_cast; rfl
      rw [e1, hF, hf]
      simp only
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      ring
    have hcd : c ≤ (d : ℝ) ^ ε := by
      have h1 : y ^ (ε / 2) ≤ ((d : ℝ) ^ 2) ^ (ε / 2) :=
        Real.rpow_le_rpow hy0.le (le_of_lt (not_le.1 hnot)) (by positivity)
      have h2 : ((d : ℝ) ^ 2) ^ (ε / 2) = (d : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
        congr 1
        push_cast; ring
      linarith
    rw [hFf, mul_comm c]
    exact mul_le_mul_of_nonneg_left hcd (hf0 d)
  -- bound on ΣF
  have hKbound : ∏ p ∈ Q, (1 + (p : ℝ) ^ ε / ((p : ℝ) - 1)) ≤ T * Real.exp (Real.exp 1 * (1 + ε)) := by
    have e1 : ∏ p ∈ Q, (1 + (p : ℝ) ^ ε / ((p : ℝ) - 1)) =
        T * ∏ p ∈ Q, (1 + ((p : ℝ) ^ ε - 1) / p) := by
      rw [hT, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p hp => factor_split (hQ p hp) ε
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ hT0.le
    calc ∏ p ∈ Q, (1 + ((p : ℝ) ^ ε - 1) / p) ≤ ∏ p ∈ Q, Real.exp (((p : ℝ) ^ ε - 1) / p) := by
          apply Finset.prod_le_prod
          · intro p hp
            have := hp2 p hp
            have : (1 : ℝ) ≤ (p : ℝ) ^ ε := Real.one_le_rpow (by linarith) hε0.le
            have : 0 ≤ ((p : ℝ) ^ ε - 1) / p := div_nonneg (by linarith) (by linarith)
            linarith
          · intro p hp
            have := Real.add_one_le_exp (((p : ℝ) ^ ε - 1) / p)
            linarith
      _ = Real.exp (∑ p ∈ Q, ((p : ℝ) ^ ε - 1) / p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.exp 1 * (1 + ε)) := by
          apply Real.exp_le_exp.2
          have hterm : ∀ p ∈ Q, ((p : ℝ) ^ ε - 1) / p ≤ Real.exp 1 * ε * (Real.log p / p) := by
            intro p hp
            have hp0 : (0 : ℝ) < p := by have := hp2 p hp; linarith
            have hlp : Real.log p < Real.log z := Real.log_lt_log hp0 (hQz p hp)
            have hlp0 : 0 ≤ Real.log p := Real.log_nonneg (by have := hp2 p hp; linarith)
            have ht1 : ε * Real.log p ≤ 1 := by nlinarith
            have h := exp_sub_one_le (mul_nonneg hε0.le hlp0) ht1
            have hpe : (p : ℝ) ^ ε = Real.exp (ε * Real.log p) := by
              rw [Real.rpow_def_of_pos hp0, mul_comm]
            rw [hpe, div_le_iff₀ hp0]
            calc Real.exp (ε * Real.log p) - 1 ≤ Real.exp 1 * (ε * Real.log p) := h
              _ = Real.exp 1 * ε * (Real.log p / p) * p := by field_simp
          calc ∑ p ∈ Q, ((p : ℝ) ^ ε - 1) / p ≤ ∑ p ∈ Q, Real.exp 1 * ε * (Real.log p / p) :=
                Finset.sum_le_sum hterm
            _ = Real.exp 1 * ε * ∑ p ∈ Q, Real.log p / p := by rw [Finset.mul_sum]
            _ ≤ Real.exp 1 * ε * (Real.log z + 1) := by
                apply mul_le_mul_of_nonneg_left (sum_log_Q Q hQ z hz hQz)
                positivity
            _ = Real.exp 1 * (1 + ε) := by
                have : ε * (Real.log z + 1) = 1 + ε := by nlinarith [hεlz]
                rw [mul_assoc, this]
  -- numerical
  have hnum : Real.exp (Real.exp 1 * (1 + ε)) * Real.exp (-8) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_two_lt_d9
    have hε1 : ε ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hl2 (Real.log_le_log (by norm_num) hz)
    have hε2 : ε ≤ 1.443 := by
      refine hε1.trans ?_
      rw [div_le_iff₀ hl2]
      nlinarith
    have hK : Real.exp 1 * (1 + ε) + -8 ≤ -Real.log 2 := by nlinarith
    calc Real.exp (Real.exp 1 * (1 + ε) + -8) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 hK
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hexp8 : 1 / c ≤ Real.exp (-8) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 8) hc1
  -- assemble
  have hsplit : ∑ d ∈ P.divisors, (if (d : ℝ) ^ 2 ≤ y then f d else 0) =
      ∑ d ∈ P.divisors, f d - ∑ d ∈ P.divisors, (if (d : ℝ) ^ 2 ≤ y then 0 else f d) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have htailsum : ∑ d ∈ P.divisors, (if (d : ℝ) ^ 2 ≤ y then 0 else f d) ≤
      (1 / c) * ∑ d ∈ P.divisors, F d := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    split_ifs with h
    · exact mul_nonneg (one_div_nonneg.2 hc0.le) (hF0 d)
    · have := htail d hd h
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc0]
      linarith
  show (1 / 2 : ℝ) * T ≤ ∑ d ∈ P.divisors, (if (d : ℝ) ^ 2 ≤ y then f d else 0)
  rw [hsplit, hsumf]
  have hFT : ∑ d ∈ P.divisors, F d ≤ T * Real.exp (Real.exp 1 * (1 + ε)) := by
    rw [hsumF]; exact hKbound
  have hfin : (1 / c) * ∑ d ∈ P.divisors, F d ≤ (1 / 2) * T := by
    calc (1 / c) * ∑ d ∈ P.divisors, F d ≤ Real.exp (-8) * (T * Real.exp (Real.exp 1 * (1 + ε))) := by
          apply mul_le_mul hexp8 hFT (Finset.sum_nonneg fun d _ => hF0 d) (Real.exp_pos _).le
      _ = T * (Real.exp (Real.exp 1 * (1 + ε)) * Real.exp (-8)) := by ring
      _ ≤ T * (1 / 2) := mul_le_mul_of_nonneg_left hnum hT0.le
      _ = (1 / 2) * T := by ring
  linarith

end P245E41R

theorem solution (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (z y : ℝ) (hz : 2 ≤ z)
    (hQz : ∀ p ∈ Q, (p : ℝ) < z) (hy : z ^ 16 ≤ y) :
    (1 / 2 : ℝ) * ∏ p ∈ Q, (1 + 1 / ((p : ℝ) - 1)) ≤
      ∑ l ∈ (∏ p ∈ Q, p).divisors,
        if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0 :=
  P245E41R.S_lower Q hQ z y hz hQz hy
