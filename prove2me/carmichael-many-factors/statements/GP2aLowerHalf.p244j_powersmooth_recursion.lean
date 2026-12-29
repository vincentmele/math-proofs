import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244j_powersmooth_recursion (y z t : ℝ) (hy : 1 ≤ y) (ht : 1 ≤ t)
    (hπ : 3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ)) :
    (1 / 2) * ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p * (PsiStar (t / p) y : ℝ) ≤
      (PsiStar t y : ℝ) * Real.log t := by
  sorry

end GP2aLowerHalf
