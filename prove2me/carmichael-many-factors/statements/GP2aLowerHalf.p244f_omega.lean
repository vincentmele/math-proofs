import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244f_omega (Y : ℝ) (hY : 1 < Y) (M : ℕ) (hM : 1 ≤ M) :
    (M.primeFactors.filter (fun q : ℕ => Real.sqrt Y < q)).card ≤ ctrlOmega0 Y M := by
  sorry

end GP2aLowerHalf
