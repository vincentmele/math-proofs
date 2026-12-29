import Mathlib

namespace GP2aLowerHalf

theorem supply_korselt_modulus :
    (∀ Y T : ℝ, 1 < Y → 1 < T → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) →
      ∀ L' : ℕ, 1 ≤ L' → (∀ p ∈ P, (p - 1) ∣ L') →
        ∀ n : ℕ, 1 < n → (n : ℝ) ≤ T → n ≡ 1 [MOD L'] →
          (L' : ℝ) < T ∧ P.card ≤ (L'.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card) ∧
    (∀ A ε : ℝ, 1 < A → 0 < ε → ∃ Y₁ : ℝ, ∀ Y T : ℝ, 1 < Y → 1 < T → Y₁ ≤ Y →
      Real.log T ≤ Real.log Y ^ A →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) →
      ∀ L' : ℕ, 1 ≤ L' → (∀ p ∈ P, (p - 1) ∣ L') →
        (∃ n : ℕ, 1 < n ∧ (n : ℝ) ≤ T ∧ n ≡ 1 [MOD L']) →
          (P.card : ℝ) ≤ Y ^ (1 - 1 / A + ε)) := by
  sorry

end GP2aLowerHalf
