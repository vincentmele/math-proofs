import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244f_kappa (Y η : ℝ) (N : ℕ) :
    35 ≤ ctrlKappa Y η N ∧
      ((ctrlKappa Y η N : ℝ) + 1) * ctrlK Y η N * (0.71 : ℝ) ^ ctrlKappa Y η N ≤ 1 / 100 := by
  sorry

end GP2aLowerHalf
