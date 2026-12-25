import Mathlib

namespace ABCarmichael

theorem p186t_large (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) (hz : 200 * q < z) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  sorry

end ABCarmichael
