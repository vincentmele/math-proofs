import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_binomial_mode
open ABCarmichael

namespace ABCarmichaelOmega

theorem binomial_mode (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    3 / (20 * Real.sqrt m) ≤
      (n.choose m : ℝ) * ((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_binomial_mode

end ABCarmichaelOmega
