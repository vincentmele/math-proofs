import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_badr (a : ℤ) (ha : a = 1 ∨ a = -1) (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ d r : ℕ, 0 < d → 1 ≤ r → (r : ℝ) ≤ x ^ (ι / 2) →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          ¬ (k / 2).Prime ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
          ∃ ℓ ∈ k.primeFactors, ℓ ≠ 2 ∧ r ∣ ℓ - 1).card : ℝ) ≤
        C * (∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * x /
          (Nat.totient r * Real.log x ^ 2) := by
  sorry

end LarsenShiftedCarmichael
