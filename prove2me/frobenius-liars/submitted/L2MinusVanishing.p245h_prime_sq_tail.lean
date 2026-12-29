import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_hr_eq_3_2

open L2MinusVanishing

/-- One dyadic block: primes `p` with `a < p ≤ 2a`. -/
lemma sqtail_block {a : ℝ} (ha : 3 ≤ a) :
    ∑ p ∈ (Finset.Icc 1 ⌊2 * a⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      2 / (a * Real.log a) := by
  have ha0 : 0 < a := by linarith
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have h32 := hr_eq_3_2 a (2 * a) (by linarith) (by linarith)
  have hl2 : Real.log (2 * a / a) + 1 ≤ 2 := by
    have : 2 * a / a = 2 := by field_simp
    rw [this]; linarith [Real.log_two_lt_d9]
  have hpos : 0 < a * Real.log a := mul_pos ha0 hlog
  calc ∑ p ∈ (Finset.Icc 1 ⌊2 * a⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊2 * a⌋₊).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ)),
          (1 / (a * Real.log a)) * (Real.log p / p) := by
        have hsub : (Finset.Icc 1 ⌊2 * a⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)) ⊆
            (Finset.Icc 1 ⌊2 * a⌋₊).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ)) := by
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, hp.2.1, hp.2.2.le⟩
        refine le_trans (Finset.sum_le_sum (fun p hp => ?_))
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => ?_))
        · rw [Finset.mem_filter] at hp
          have hpa : a < p := hp.2.2
          have hp0 : (0 : ℝ) < p := by linarith
          have hlp : Real.log a ≤ Real.log p := Real.log_le_log ha0 hpa.le
          show (1 : ℝ) / (p : ℝ) ^ 2 ≤ (1 / (a * Real.log a)) * (Real.log p / p)
          rw [show (1 / (a * Real.log a)) * (Real.log p / p) = Real.log p / (a * Real.log a * p) by
            field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul hpa.le hlp hlog.le hp0.le, mul_pos hp0 hlog]
        · exact mul_nonneg (one_div_nonneg.2 hpos.le)
            (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    _ = (1 / (a * Real.log a)) * ∑ p ∈ (Finset.Icc 1 ⌊2 * a⌋₊).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ)),
          Real.log p / p := by rw [Finset.mul_sum]
    _ ≤ (1 / (a * Real.log a)) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.2 hpos.le); linarith
    _ = 2 / (a * Real.log a) := by ring

lemma sqtail_K {w : ℝ} (hw : 3 ≤ w) (K : ℕ) :
    ∑ p ∈ (Finset.Icc 1 ⌊2 ^ K * w⌋₊).filter (fun p : ℕ => p.Prime ∧ w < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      4 / (w * Real.log w) * (1 - (1 / 2) ^ K) := by
  have hw0 : 0 < w := by linarith
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  induction K with
  | zero =>
    have : (Finset.Icc 1 ⌊(2 : ℝ) ^ 0 * w⌋₊).filter (fun p : ℕ => p.Prime ∧ w < (p : ℝ)) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, pow_zero,
        one_mul, not_and]
      intro hp _ hwp
      have := (Nat.le_floor_iff hw0.le).1 hp.2
      linarith
    rw [this]; simp
  | succ K ih =>
    set a : ℝ := 2 ^ K * w with ha
    have ha3 : 3 ≤ a := by
      have : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
      nlinarith
    have hwa : w ≤ a := by
      have : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
      nlinarith
    have hnext : (2 : ℝ) ^ (K + 1) * w = 2 * a := by rw [ha]; ring
    rw [hnext]
    set Fn := (Finset.Icc 1 ⌊2 * a⌋₊).filter (fun p : ℕ => p.Prime ∧ w < (p : ℝ)) with hFn
    rw [← Finset.sum_filter_add_sum_filter_not Fn (fun p : ℕ => (p : ℝ) ≤ a)]
    have h1 : ∑ p ∈ Fn.filter (fun p : ℕ => (p : ℝ) ≤ a), (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ (Finset.Icc 1 ⌊a⌋₊).filter (fun p : ℕ => p.Prime ∧ w < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => by positivity)
      simp only [hFn, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1.1, (Nat.le_floor_iff (by linarith)).2 hp.2⟩, hp.1.2⟩
    have h2 : ∑ p ∈ Fn.filter (fun p : ℕ => ¬ (p : ℝ) ≤ a), (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ (Finset.Icc 1 ⌊2 * a⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => by positivity)
      simp only [hFn, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.1, not_le.1 hp.2⟩
    have h3 := sqtail_block ha3
    have h4 : 2 / (a * Real.log a) ≤ 2 / (2 ^ K * (w * Real.log w)) := by
      have hlog : Real.log w ≤ Real.log a := Real.log_le_log hw0 hwa
      have : 2 ^ K * (w * Real.log w) ≤ a * Real.log a := by
        rw [ha]; nlinarith [mul_pos hw0 hlogw, one_le_pow₀ (M₀ := ℝ) (n := K) (a := 2) (by norm_num),
          mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 ^ K * w)]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
    have h5 : 2 / (2 ^ K * (w * Real.log w)) = 4 / (w * Real.log w) * ((1 / 2) ^ (K + 1)) := by
      rw [pow_succ, one_div_pow]
      field_simp
      ring
    have h6 : 4 / (w * Real.log w) * (1 - (1 / 2) ^ K) + 4 / (w * Real.log w) * ((1 / 2) ^ (K + 1)) =
        4 / (w * Real.log w) * (1 - (1 / 2) ^ (K + 1)) := by
      rw [pow_succ]; ring
    have : ⌊a⌋₊ = ⌊2 ^ K * w⌋₊ := by rw [ha]
    rw [this] at h1
    linarith

theorem solution (w : ℝ) (hw : 3 ≤ w) (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ w < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      4 / (w * Real.log w) := by
  have hw0 : 0 < w := by linarith
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((N : ℝ) / w) (by norm_num : (1 : ℝ) < 2)
  have hNK : N ≤ ⌊2 ^ K * w⌋₊ := by
    apply Nat.le_floor
    rw [div_lt_iff₀ hw0] at hK
    exact hK.le
  have h1 : ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ w < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ p ∈ (Finset.Icc 1 ⌊2 ^ K * w⌋₊).filter (fun p : ℕ => p.Prime ∧ w < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => by positivity)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hNK⟩, hp.2⟩
  have h2 := sqtail_K hw K
  have h3 : (0 : ℝ) < 4 / (w * Real.log w) := by positivity
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  nlinarith
