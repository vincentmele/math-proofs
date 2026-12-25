import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210h_power_eq

namespace HigherCarmichael

theorem p210h_power_eq (p m k J : ℕ) [Fact p.Prime] (hmp : m ≤ p) (hk : 1 ≤ k)
    (hJ : ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1])
    (A : Type) [CommRing A] [Algebra (ZMod p) A]
    (hgen : ∃ s : Finset A, s.card ≤ m ∧ Submodule.span (ZMod p) (s : Set A) = ⊤)
    (x : A) : x ^ (p * k) = x ^ (p ^ (J + 1)) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210h_power_eq

end HigherCarmichael
