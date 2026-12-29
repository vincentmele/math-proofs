import Mathlib

namespace GP2aLowerHalf

theorem divisors_of_modulus (A C ε : ℝ) (hA : 1 < A) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ Y₁ : ℝ, ∀ Y : ℝ, Y₁ ≤ Y → ∀ L : ℕ, 1 ≤ L → Real.log (L : ℝ) ≤ C * Real.log Y ^ A →
      ((L.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card : ℝ) ≤ Y ^ (1 - 1 / A + ε) := by
  sorry

end GP2aLowerHalf
