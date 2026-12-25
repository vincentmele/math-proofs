import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210h_exponent

namespace HigherCarmichael

theorem p210h_exponent (m p k : ℕ) (hp : 2 ≤ p)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∃ i : ℕ, k ≡ p ^ i [MOD p ^ r - 1]) :
    ∃ J : ℕ, ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1] := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210h_exponent

end HigherCarmichael
