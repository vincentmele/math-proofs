import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217d_largest_prime_lower
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217d_largest_prime_lower (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Squarefree n →
    1 - η ≤ Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217d_largest_prime_lower

end ABCarmichaelOmega
