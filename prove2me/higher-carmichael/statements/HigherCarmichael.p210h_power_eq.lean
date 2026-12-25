import Mathlib

namespace HigherCarmichael

theorem p210h_power_eq (p m k J : ℕ) [Fact p.Prime] (hmp : m ≤ p) (hk : 1 ≤ k)
    (hJ : ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1])
    (A : Type) [CommRing A] [Algebra (ZMod p) A]
    (hgen : ∃ s : Finset A, s.card ≤ m ∧ Submodule.span (ZMod p) (s : Set A) = ⊤)
    (x : A) : x ^ (p * k) = x ^ (p ^ (J + 1)) := by
  sorry

end HigherCarmichael
