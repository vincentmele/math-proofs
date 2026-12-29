import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_6_bt_sum
import Theorems.Thm_L2MinusVanishing_p245k_smooth_sum

namespace L2MinusVanishing

open Classical in
theorem p245k_sum_types : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ 𝒯 : Finset (ℕ × Finset ℕ),
    (∀ τ ∈ 𝒯, 1 ≤ τ.1 ∧ (∀ ℓ ∈ τ.2, ℓ.Prime ∧ y1 x < ℓ ∧ (ℓ : ℝ) ≤ T1 x) ∧
      (∀ p : ℕ, p.Prime → p ∣ τ.1 → t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ ∃ ℓ ∈ τ.2, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) ∧
      ∃ f : ℕ → ℕ, Set.InjOn f (τ.2 : Set ℕ) ∧
        ∀ ℓ ∈ τ.2, (f ℓ).Prime ∧ f ℓ ∣ τ.1 ∧ (f ℓ % ℓ = 1 ∨ f ℓ % ℓ = ℓ - 1)) →
    ∑ τ ∈ 𝒯, (2 : ℝ) ^ τ.2.card / ((τ.1 : ℝ) * ((∏ ℓ ∈ τ.2, ℓ : ℕ) : ℝ)) ≤ Real.exp 1 := by
  sorry

end L2MinusVanishing
