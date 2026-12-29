import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_1_brun_progression
import Theorems.Thm_L2MinusVanishing_p245k_crt

namespace L2MinusVanishing

open Classical in
theorem p245k_type_bound : ∃ B x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (R Λ : Finset ℕ) (n1 : ℕ),
    R ⊆ primesIcc5 (y1 x) → 1 ≤ n1 → (n1 : ℝ) ≤ x ^ (1 / 4 : ℝ) →
    ((∏ ℓ ∈ Λ, ℓ : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) → (∀ ℓ ∈ Λ, ℓ.Prime ∧ y1 x < ℓ) →
    (∀ p : ℕ, p.Prime → p ∣ n1 → t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ p ∉ Λ) →
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 1 ∧
        (∀ ℓ ∈ primesIcc5 (y1 x), (ℓ ∣ n + 1 ↔ ℓ ∈ R)) ∧ (∀ ℓ ∈ Λ, ℓ ∣ n + 1) ∧ n1 ∣ n ∧
        ∀ p : ℕ, p ∈ Sprime x R → p ∉ Λ → ¬ p ∣ n / n1)).card : ℝ) ≤
      B * x * rhoR (y1 x) R * 2 ^ Λ.card *
        (∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ))) /
        ((n1 : ℝ) * ((∏ ℓ ∈ Λ, ℓ : ℕ) : ℝ)) := by
  sorry

end L2MinusVanishing
