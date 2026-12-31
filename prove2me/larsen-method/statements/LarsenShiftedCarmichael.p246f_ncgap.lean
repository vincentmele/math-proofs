import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_ncgap (k : ℕ) (hk : 0 < k) (hk4 : k % 4 = 2) (R₁ R₂ : ℝ)
    (hbig : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → R₂ ≤ (ℓ : ℝ))
    (hgap : ∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 → ∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1)
    (C : Finset ℕ) (D : ℝ)
    (hNC : ∀ r : ℕ, r.Prime → 3 ≤ r → (r : ℝ) < R₁ → ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ r = 1 →
      ∀ z : ℂ, (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ)) :
    ∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < R₂ → ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ s = 1 →
      ∀ z : ℂ, (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
