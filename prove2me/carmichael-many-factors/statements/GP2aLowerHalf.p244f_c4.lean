import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem p244f_c4 (κ m R : ℕ) (η D : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hD : 0 < D) (hm : 1 ≤ m)
    (hmR : m + κ / 2 = R) (hκR : 2 * κ ≤ R)
    (hC4 : Real.log (40 * Real.exp 2 * ((κ : ℝ) + 1)) + Real.log D + 1 / 2 * Real.log R ≤
      (3 / 4 * R - (κ : ℝ) / 2 - 1) * (Real.log (1 / η) - Real.log 3)) :
    40 * Real.exp 2 * ((κ : ℝ) + 1) * Real.sqrt m * D * (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) ≤ 1 := by
  sorry

end GP2aLowerHalf
