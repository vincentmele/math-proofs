import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217d_omega_upper (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Squarefree n →
    (n.primeFactors.card : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 + η := by
  sorry

end ABCarmichaelOmega
