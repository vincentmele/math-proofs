import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_lam (y ι ρ : ℝ) (hy : 16 ≤ y) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (Q₁ Q₂ : Finset ℕ) (hdisj : Disjoint Q₁ Q₂)
    (hQ : ∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ (q : ℝ) ≤ y ∧ Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧
      1 ≤ ((q - 1) / 2).primeFactors.card ∧ ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hcard : y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ 21 ≤ (Q₁.card : ℝ))
    (hcardU : (Q₁.card : ℝ) + Q₂.card ≤ y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ 20)
    (hU : (((Q₁ ∪ Q₂).biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι))
    (hmult : ∀ p : ℕ, p.Prime → (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ y ^ ρ) :
    ¬ 4 ∣ carLam (∏ q ∈ Q₁ ∪ Q₂, q) ∧ 2 ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) ∧
      y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log (carLam (∏ q ∈ Q₁ ∪ Q₂, q)) ∧
      Real.log (carLam (∏ q ∈ Q₁ ∪ Q₂, q)) ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + ρ) ∧
      ((Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors.card : ℝ) ≤ 31 * y ^ (1 / 6 - 2 * ι) ∧
      ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 → y ^ ((1 : ℝ) / 6 - ι) ≤ (r : ℝ) := by
  sorry

end LarsenShiftedCarmichael
