import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_group (y Y : ℝ) (hy : 1 ≤ y) (hY : 1 ≤ Y) (ℓ : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ)
    (B : Finset ℕ) :
    ∑ q ∈ Q.filter (fun q => ¬ Disjoint ((q - 1) / 2).primeFactors B),
        ∏ p ∈ ((q - 1) / 2).primeFactors \ B, (Y / p) ≤
      ((B.powerset.filter fun C => C.Nonempty ∧ C.card ≤ ℓ).card : ℝ) *
        (Y ^ (ℓ - 1) * (1 + Real.log y)) := by
  sorry

end LarsenShiftedCarmichael
