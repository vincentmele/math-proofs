import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_twoval (a : ℤ) (ha : a = 1 ∨ a = -1) (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ d d' : ℕ, 0 < d → 0 < d' → d ≠ d' →
      (d : ℝ) ≤ x → (d' : ℝ) ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧ (((d' * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) ≤
        C * (∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ))) * Real.log (Real.log x) * x /
          Real.log x ^ 3 := by
  sorry

end LarsenShiftedCarmichael
