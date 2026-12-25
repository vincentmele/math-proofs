import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_ShuniaWilliams_prescribed_class_count
import Theorems.Thm_WilliamsVariants_s_number_properties
import Theorems.Thm_WilliamsVariants_frobenius_of_inert

open WilliamsVariants Polynomial Classical in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (m t : ℕ) (D : ℤ), 1 < m → Odd m → (t ^ 2 + 1) % m = 0 →
      (D % 4 = 0 ∨ D % 4 = 1) →
      (∀ p : ℕ, p.Prime → p % 48 = 35 → p % m = t % m → jacobiSym D p = -1) →
      ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter (fun n : ℕ =>
          IsSNumber n ∧ ShuniaWilliams.IsCarmichael n ∧
          (∀ p ∈ n.primeFactors, jacobiSym D p = -1) ∧ jacobiSym D n = -1 ∧
          ∀ P Q : ℤ, P ^ 2 - 4 * Q = D →
            quadPoly n P Q ∣ X ^ n - (C (P : ZMod n) - X))).card : ℝ) := by
  obtain ⟨c, hc, h5⟩ := ShuniaWilliams.prescribed_class_count
  refine ⟨c, hc, fun m t D hm hmo ht hD hin => ?_⟩
  obtain ⟨T₀, hT⟩ := h5 m t hm hmo ht
  obtain ⟨P₀, Q₀, hPQ⟩ : ∃ P Q : ℤ, P ^ 2 - 4 * Q = D := by
    rcases hD with h | h
    · exact ⟨0, -(D / 4), by rw [show (0 : ℤ) ^ 2 = 0 by norm_num]; omega⟩
    · exact ⟨1, -((D - 1) / 4), by rw [show (1 : ℤ) ^ 2 = 1 by norm_num]; omega⟩
  refine ⟨T₀, fun T hT0 => (hT T hT0).trans ?_⟩
  refine Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right _ ?_))
  intro n _ hn
  obtain ⟨hC12, hcls⟩ := hn
  have hS : IsSNumber n := ⟨hC12.1, hC12.2.1, hC12.2.2.1, fun p hp => (hC12.2.2.2 p hp).2⟩
  have hjp : ∀ p ∈ n.primeFactors, jacobiSym D p = -1 := fun p hp =>
    hin p (Nat.prime_of_mem_primeFactors hp) (hcls p hp).1 (hcls p hp).2
  refine ⟨hS, (s_number_properties n hS).2.1, hjp, ?_, ?_⟩
  · have := (frobenius_of_inert n hS P₀ Q₀ (by rw [hPQ]; exact hjp)).2.1
    rwa [hPQ] at this
  · intro P Q hpq
    exact (frobenius_of_inert n hS P Q (by rw [hpq]; exact hjp)).1
