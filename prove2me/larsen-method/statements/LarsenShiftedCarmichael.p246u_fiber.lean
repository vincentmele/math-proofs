import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_fiber (x z : ℝ) (hz : 1 < z) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ z < p)
    (S : ℕ → Finset ℕ) (hS : ∀ p ∈ P, ∀ k' ∈ S p, 1 ≤ k' ∧ ((2 * p * k' : ℕ) : ℝ) ≤ x) :
    ∑ p ∈ P, ((S p).card : ℝ) ≤
      (Real.log x / Real.log z) * ((P.biUnion fun p => (S p).image fun k' => 2 * p * k').card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
