import Mathlib
import P2MRelease.Close
import Proofs.Sol_MertensTheorems_mertens_second


namespace MertensTheorems

/-- Mertens' second theorem, in sharp form: the sum of reciprocals of the primes up to `n`
equals `log log n + M` up to an error `O(1 / log n)`. -/
theorem mertens_second :
    ∃ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |(∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, (1:ℝ)/p)
        - (Real.log (Real.log n) + M)| ≤ C / Real.log n := by
  p2m_close @P2MRelease.sol_MertensTheorems_mertens_second

end MertensTheorems
