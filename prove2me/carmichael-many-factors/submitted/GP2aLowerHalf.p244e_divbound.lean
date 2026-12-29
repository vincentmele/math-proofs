import Mathlib

namespace GP2aLowerHalf

theorem p244e_divbound_aux (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ η := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max 1 (1 / (η * Real.log 2)) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by rw [hc]; exact le_max_left _ _
  have hc2 : 1 ≤ c * (η * Real.log 2) := by
    have : 1 / (η * Real.log 2) ≤ c := by rw [hc]; exact le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  -- one prime
  have key : ∀ (p e : ℕ), 2 ≤ p → ((e : ℝ) + 1) ≤ c * ((p : ℝ) ^ ((e : ℝ) * η)) := by
    intro p e hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have h1 : (2 : ℝ) ^ ((e : ℝ) * η) ≤ (p : ℝ) ^ ((e : ℝ) * η) :=
      Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    have h2 : (1 : ℝ) + (e : ℝ) * η * Real.log 2 ≤ (2 : ℝ) ^ ((e : ℝ) * η) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := Real.add_one_le_exp (Real.log 2 * ((e : ℝ) * η))
      nlinarith
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    have : (e : ℝ) + 1 ≤ c * (1 + (e : ℝ) * η * Real.log 2) := by
      have e1 : c * (1 + (e : ℝ) * η * Real.log 2) = c + (e : ℝ) * (c * (η * Real.log 2)) := by ring
      rw [e1]
      nlinarith
    calc (e : ℝ) + 1 ≤ c * (1 + (e : ℝ) * η * Real.log 2) := this
      _ ≤ c * ((2 : ℝ) ^ ((e : ℝ) * η)) := by gcongr
      _ ≤ c * ((p : ℝ) ^ ((e : ℝ) * η)) := by gcongr
  -- big primes
  have big : ∀ (p e : ℕ), 2 ≤ (p : ℝ) ^ η → ((e : ℝ) + 1) ≤ ((p : ℝ) ^ ((e : ℝ) * η)) := by
    intro p e hp
    have h1 : ((e : ℝ) + 1) ≤ (2 : ℝ) ^ e := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ e ≤ ((p : ℝ) ^ η) ^ e := pow_le_pow_left₀ (by norm_num) hp e
    have h3 : ((p : ℝ) ^ η) ^ e = (p : ℝ) ^ ((e : ℝ) * η) := by
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm]
    linarith
  -- number of small primes
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈(2 : ℝ) ^ (1 / η)⌉₊ := ⟨_, rfl⟩
  refine ⟨c ^ K, one_le_pow₀ hc1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.card_divisors hn0]
  have hnprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
    push_cast; rfl
  have hnη : (n : ℝ) ^ η = ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * η) := by
    rw [hnprod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    apply Finset.prod_congr rfl
    intro p _
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm]
  rw [hnη, Nat.cast_prod]
  set q : ℕ → Prop := fun p => (p : ℝ) ^ η < 2 with hq
  classical
  have hterm : ∀ p ∈ n.primeFactors,
      (((n.factorization p + 1 : ℕ)) : ℝ) ≤
        (if q p then c else 1) * ((p : ℝ) ^ ((n.factorization p : ℝ) * η)) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    push_cast
    split_ifs with h
    · exact key p _ hp2
    · rw [one_mul]; exact big p _ (not_lt.1 h)
  have h1 : ∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ)) : ℝ) ≤
      ∏ p ∈ n.primeFactors, ((if q p then c else 1) * ((p : ℝ) ^ ((n.factorization p : ℝ) * η))) :=
    Finset.prod_le_prod (fun p _ => by positivity) hterm
  rw [Finset.prod_mul_distrib] at h1
  have h2 : ∏ p ∈ n.primeFactors, (if q p then c else 1) = c ^ (n.primeFactors.filter q).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have h3 : (n.primeFactors.filter q).card ≤ K := by
    have : n.primeFactors.filter q ⊆ Finset.range K := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      have hlt : (p : ℝ) ^ η < 2 := hp.2
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have : (p : ℝ) < (2 : ℝ) ^ (1 / η) := by
        have := Real.rpow_lt_rpow (by positivity) hlt (show 0 < 1 / η by positivity)
        rwa [← Real.rpow_mul hp0, mul_one_div_cancel hη.ne', Real.rpow_one] at this
      have h4 : (p : ℝ) < K := by
        rw [hK]; exact this.trans_le (Nat.le_ceil _)
      exact_mod_cast h4
    simpa using Finset.card_le_card this
  calc _ ≤ _ := h1
    _ = c ^ (n.primeFactors.filter q).card * ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * η) := by
        rw [h2]
    _ ≤ c ^ K * ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * η) := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 h3)
        exact Finset.prod_nonneg (fun p _ => by positivity)

end GP2aLowerHalf

open GP2aLowerHalf

theorem solution (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ η :=
  p244e_divbound_aux η hη
