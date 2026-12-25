import Mathlib
import P2MRelease.Close
import Proofs.Sol_Erdos1210_mertens_reciprocal_prime_upper

namespace Erdos1210

theorem mertens_reciprocal_prime_upper :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      Finset.sum (Finset.filter Nat.Prime (Finset.range n)) (fun p => 1 / (p : ℝ)) ≤
        Real.log (Real.log (n : ℝ)) + C := by p2m_close @P2MRelease.sol_Erdos1210_mertens_reciprocal_prime_upper

end Erdos1210
