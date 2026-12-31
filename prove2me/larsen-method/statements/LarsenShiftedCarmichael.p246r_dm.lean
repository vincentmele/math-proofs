import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_dm (y Y : ℝ) (hy : 1 ≤ y) (hY : 1 ≤ Y) (ℓ k : ℕ) (hℓ : ℓ ≤ 6) (hk : 1 ≤ k)
    (Q₀ : Finset ℕ)
    (hQ : ∀ q ∈ Q₀, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ)
    (hbig : ∀ q ∈ Q₀, ∀ p ∈ ((q - 1) / 2).primeFactors, Y ≤ (p : ℝ)) :
    (∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧
        ¬ Disjoint ((q - 1) / 2).primeFactors ((q' - 1) / 2).primeFactors),
        ∏ a ∈ ((q' - 1) / 2).primeFactors \ ((q - 1) / 2).primeFactors, (Y / a) ≤
      2 ^ ℓ * (Y ^ (ℓ - 1) * (1 + Real.log y))) ∧
    (∀ p ∈ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors),
      ∀ C ⊆ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors), C.card ≤ (k - 1) * (ℓ + 1) →
        ∑ q ∈ Q₀.filter (fun q => p ∈ ((q - 1) / 2).primeFactors),
          ∏ a ∈ ((q - 1) / 2).primeFactors \ C, (Y / a) ≤
        (7 * (k : ℝ)) ^ 6 * (Y ^ (ℓ - 1) * (1 + Real.log y))) := by
  sorry

end LarsenShiftedCarmichael
