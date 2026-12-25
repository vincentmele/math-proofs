import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_card_large_prime_divisors
open Real Filter
open scoped Topology

namespace ACarmichael

theorem card_large_prime_divisors (M : ℕ) (hM : M ≠ 0) (r : ℝ) (hr : 1 < r) :
    ((M.primeFactors.filter (fun p : ℕ => r < p)).card : ℝ) * Real.log r ≤ Real.log M := by
  p2m_close @P2MRelease.sol_ACarmichael_card_large_prime_divisors

end ACarmichael
