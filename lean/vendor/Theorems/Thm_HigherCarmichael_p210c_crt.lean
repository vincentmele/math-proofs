import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210c_crt
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_crt (Q : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ p ∈ Q, m p ≠ 0)
    (hc : ∀ p ∈ Q, ∀ q ∈ Q, p ≡ q [MOD Nat.gcd (m p) (m q)]) :
    ∃ g : ℕ, ∀ p ∈ Q, g ≡ p [MOD m p] := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210c_crt

end HigherCarmichael
