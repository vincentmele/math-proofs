import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217b_lower

namespace ABCarmichaelOmega

theorem p217b_lower (n k : ℕ) (hsq : Squarefree n) (hk : n.primeFactors.card = k) :
    ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_lower

end ABCarmichaelOmega
