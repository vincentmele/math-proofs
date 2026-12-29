import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244j_theta_upper (y lam : ℝ) (hy : 2 ≤ y) (hl1 : 1 ≤ lam) (hl2 : lam ≤ Real.log y) :
    ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime,
        Real.log p / p * Real.exp (lam * Real.log p / Real.log y) ≤
      8 * Real.exp lam * Real.log y / lam := by
  sorry

end GP2aLowerHalf
