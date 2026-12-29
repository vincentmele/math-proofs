import Mathlib

namespace GP2aLowerHalf

theorem p244e_divbound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ η := by
  sorry

end GP2aLowerHalf
