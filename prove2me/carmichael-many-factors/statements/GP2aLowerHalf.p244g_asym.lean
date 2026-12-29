import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244g_asym :
    (∀ K p q : ℝ, p < q → ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * t ^ p ≤ t ^ q) ∧
    (∀ K q : ℝ, 0 < q → ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * Real.log t ≤ t ^ q) ∧
    (∀ K p c : ℝ, 0 < c → ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * t ^ p ≤ Real.exp (c * t)) := by
  sorry

end GP2aLowerHalf
