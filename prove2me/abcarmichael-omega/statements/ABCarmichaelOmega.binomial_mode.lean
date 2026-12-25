import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem binomial_mode (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    3 / (20 * Real.sqrt m) ≤
      (n.choose m : ℝ) * ((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m) := by
  sorry

end ABCarmichaelOmega
