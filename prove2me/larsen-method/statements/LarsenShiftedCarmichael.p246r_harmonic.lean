import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_harmonic (y Y : ℝ) (hy : 1 ≤ y) (hY : 0 ≤ Y) (ℓ : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ)
    (C : Finset ℕ) :
    ∑ q ∈ Q.filter (fun q => C ⊆ ((q - 1) / 2).primeFactors),
        ∏ p ∈ ((q - 1) / 2).primeFactors \ C, (Y / p) ≤ Y ^ (ℓ - C.card) * (1 + Real.log y) := by
  sorry

end LarsenShiftedCarmichael
