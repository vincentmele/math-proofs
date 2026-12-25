import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217d_largest_prime_lower (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Squarefree n →
    1 - η ≤ Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ)) := by
  sorry

end ABCarmichaelOmega
