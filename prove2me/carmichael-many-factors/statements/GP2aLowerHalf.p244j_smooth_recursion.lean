import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244j_smooth_recursion (y t : ℝ) (K : ℕ) (hy : 2 ≤ y) (hyt : y ≤ t) (hK : t < 2 ^ (K + 1)) :
    (PsiSmooth t y : ℝ) * Real.log (t / y) ≤
      ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 K,
          Real.log p * (PsiSmooth (t / p ^ k) y : ℝ) +
        (PsiSmooth (t / y) y : ℝ) * Real.log t := by
  sorry

end GP2aLowerHalf
