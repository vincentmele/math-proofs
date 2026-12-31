import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_qnum (ι ρ C y : ℝ) (κ : ℕ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 18 - 3 * ι) (hC : 0 < C) (hy1 : 1 ≤ y) (hL : 2 ≤ Real.log y)
    (H2 : y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ)
    (ℓ : ℕ) (hℓ2 : 2 ≤ ℓ) (hℓ6 : ℓ ≤ 6) (Q₀ : Finset ℕ)
    (hQ₀ : ∀ q ∈ Q₀, q.Prime ∧ y / Real.log y ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ Odd ((q - 1) / 2) ∧
      Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
      ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hcard : C * y / Real.log y ^ 3 ≤ (Q₀.card : ℝ)) :
    ∃ π₃ : ℝ, 0 ≤ π₃ ∧ π₃ ≤ 1 ∧
      π₃ * ∑ q ∈ Q₀, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ) =
        y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) ∧
      π₃ * (y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) ≤ y ^ ρ * Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ∧
      π₃ ≤ y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ∧
      ∀ F ⊆ Q₀, 0 ≤ π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ) ∧
        π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ) ≤
          y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) ∧
        2 * (F.card : ℝ) * (y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ)) ≤
          3 * Real.log y ^ 4 * Q₀.card *
            (π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ)) := by
  sorry

end LarsenShiftedCarmichael
