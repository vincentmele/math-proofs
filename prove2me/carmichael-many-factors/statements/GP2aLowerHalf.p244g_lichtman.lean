import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244g_lichtman :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧
        (p - 1) ∣ lcmUpTo (Y ^ (3 / 10 : ℝ)) ^ Nat.log 2 ⌊Y⌋₊) ∧
      Y ^ (24 / 25 : ℝ) ≤ P.card := by
  sorry

end GP2aLowerHalf
