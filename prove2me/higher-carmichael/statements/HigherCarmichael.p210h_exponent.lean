import Mathlib

namespace HigherCarmichael

theorem p210h_exponent (m p k : ℕ) (hp : 2 ≤ p)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∃ i : ℕ, k ≡ p ^ i [MOD p ^ r - 1]) :
    ∃ J : ℕ, ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1] := by
  sorry

end HigherCarmichael
