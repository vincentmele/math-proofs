import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_4_3_minus (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, ∀ (d : ℕ) (x : ℝ), 2 ≤ x →
      ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k - 1).Prime ∧ x ^ ι ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
        C * (∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * x /
          Real.log x ^ 2 := by
  sorry

end LarsenShiftedCarmichael
