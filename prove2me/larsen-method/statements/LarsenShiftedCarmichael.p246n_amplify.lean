import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246n_amplify (s n w : ℕ) (hn : 0 < n) (X D : ℝ) (hnD : 4 * (n : ℝ) ≤ D)
    (P : Finset ℕ) (S : ((ℓ : ℕ) → DirichletCharacter ℂ ℓ) → Finset ℕ)
    (𝒴 : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ))
    (h𝒴 : ∀ ψ ∈ 𝒴, (∀ ℓ ∈ S ψ, ℓ.Prime ∧ ψ ℓ ≠ 1 ∧ ψ ℓ ^ s = 1 ∧ ∀ p ∈ P, ¬ ℓ ∣ p) ∧
      (∀ ℓ ∉ S ψ, ψ ℓ = 1) ∧ (S ψ).card ≤ w ∧ ((∏ ℓ ∈ S ψ, ℓ : ℕ) : ℝ) < 2 * X ∧
      ∃ z : ℂ, D * ((P.filter fun p => ∏ ℓ ∈ S ψ, ψ ℓ (p : ZMod ℓ) ≠ z).card : ℝ) < P.card)
    (hcross : ∀ ℓ : ℕ, 2 * n * w * (𝒴.filter fun ψ => ℓ ∈ S ψ).card ≤ 𝒴.card) :
    ∃ Z : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ),
      ((𝒴.card : ℝ) / 2) ^ n ≤ (Z.card : ℝ) * (n : ℝ) ^ (n * w) ∧
      ∀ Ψ ∈ Z, ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime ∧ Ψ ℓ ≠ 1 ∧ Ψ ℓ ^ s = 1) ∧ (∀ ℓ ∉ T, Ψ ℓ = 1) ∧
        ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) ≤ (2 * X) ^ n ∧
        (P.card : ℝ) ≤ 2 * ‖∑ p ∈ P, ∏ ℓ ∈ T, Ψ ℓ (p : ZMod ℓ)‖ := by
  sorry

end LarsenShiftedCarmichael
