import Mathlib

theorem solution (K : ℕ) (c : ℤ) (hc4 : c % 4 = 3) (y ι : ℝ) (p k : ℕ) (hp : p.Prime)
    (hk1 : 1 < k) (hpk : ¬ p ∣ k) (hsq : Squarefree k) (hpr : (2 * p * k + 1).Prime)
    (hcong : ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)])
    (hy : ((2 * p * k + 1 : ℕ) : ℝ) ≤ y) (hpW : y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hkW : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k → y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)) :
    (2 * p * k + 1).Prime ∧ ((2 * p * k + 1 : ℕ) : ℝ) ≤ y ∧
      ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)] ∧
      Odd ((2 * p * k + 1 - 1) / 2) ∧ Squarefree ((2 * p * k + 1 - 1) / 2) ∧
      2 ≤ ((2 * p * k + 1 - 1) / 2).primeFactors.card ∧
      ∀ ℓ ∈ ((2 * p * k + 1 - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ) := by
  have hm : (2 * p * k + 1 - 1) / 2 = p * k := by
    have : 2 * p * k = 2 * (p * k) := by ring
    omega
  rw [hm]
  have hp0 : p ≠ 0 := hp.ne_zero
  have hk0 : k ≠ 0 := by omega
  refine ⟨hpr, hy, hcong, ?_, ?_, ?_, ?_⟩
  · -- oddness from the congruence modulo 4
    have h4 : ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD 4] :=
      Int.ModEq.of_dvd ⟨K, by push_cast; ring⟩ hcong
    have h5 : ((2 * p * k + 1 : ℕ) : ℤ) % 4 = 3 := by
      have := h4; unfold Int.ModEq at this; omega
    have h6 : (2 * p * k + 1) % 4 = 3 := by omega
    have : 2 * p * k = 2 * (p * k) := by ring
    rw [Nat.odd_iff]
    omega
  · rw [Nat.squarefree_mul_iff]
    exact ⟨(Nat.Prime.coprime_iff_not_dvd hp).2 hpk, hp.squarefree, hsq⟩
  · have hmin : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hne : p ≠ k.minFac := by
      intro h
      exact hpk (h ▸ Nat.minFac_dvd k)
    have hsub : ({p, k.minFac} : Finset ℕ) ⊆ (p * k).primeFactors := by
      intro ℓ hℓ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rw [Nat.mem_primeFactors]
      rcases hℓ with rfl | rfl
      · exact ⟨hp, dvd_mul_right _ _, by positivity⟩
      · exact ⟨hmin, (Nat.minFac_dvd k).trans (dvd_mul_left _ _), by positivity⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  · intro ℓ hℓ
    rw [Nat.primeFactors_mul hp0 hk0, Finset.mem_union] at hℓ
    rcases hℓ with h | h
    · rw [hp.primeFactors, Finset.mem_singleton] at h
      subst h; exact hpW
    · exact hkW ℓ (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
