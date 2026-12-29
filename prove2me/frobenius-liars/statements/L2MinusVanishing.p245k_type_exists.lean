import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_6_1_key_step

namespace L2MinusVanishing

open Classical in
theorem p245k_type_exists : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 12 = 1 →
    L2minus n ≠ 0 →
    (¬ ∃ d : ℕ, (d ∣ n ∨ d ∣ n + 1) ∧ x ^ (1 / 4 : ℝ) < d ∧ (Pplus d : ℝ) ≤ T1 x) →
    ∃ (R Λ : Finset ℕ) (n1 : ℕ), R ⊆ primesIcc5 (y1 x) ∧ 1 ≤ n1 ∧ (n1 : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧
      ((∏ ℓ ∈ Λ, ℓ : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧ (∀ ℓ ∈ Λ, ℓ.Prime ∧ y1 x < ℓ ∧ (ℓ : ℝ) ≤ T1 x) ∧
      (∀ p : ℕ, p.Prime → p ∣ n1 →
        t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ p ∉ Λ ∧ ∃ ℓ ∈ Λ, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) ∧
      (∃ f : ℕ → ℕ, Set.InjOn f (Λ : Set ℕ) ∧
        ∀ ℓ ∈ Λ, (f ℓ).Prime ∧ f ℓ ∣ n1 ∧ (f ℓ % ℓ = 1 ∨ f ℓ % ℓ = ℓ - 1)) ∧
      (∀ ℓ ∈ primesIcc5 (y1 x), (ℓ ∣ n + 1 ↔ ℓ ∈ R)) ∧ (∀ ℓ ∈ Λ, ℓ ∣ n + 1) ∧ n1 ∣ n ∧
      ∀ p : ℕ, p ∈ Sprime x R → p ∉ Λ → ¬ p ∣ n / n1 := by
  sorry

end L2MinusVanishing
