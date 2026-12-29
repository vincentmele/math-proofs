import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244j_theta_lower (y w : ℝ) (hw : 5 ≤ w) (hy : 100000000 ≤ y * Real.exp (-w)) :
    w / 20 ≤ ∑ p ∈ (Finset.Ioc ⌊y * Real.exp (-w)⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / p := by
  sorry

end GP2aLowerHalf
