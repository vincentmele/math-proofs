import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem brun_titchmarsh_interval (y z : ℝ) (hy : 0 < y) (hz : 1 < z) :
    ({p : ℕ | p.Prime ∧ y < p ∧ (p : ℝ) ≤ y + z}.ncard : ℝ) < 2 * z / Real.log z := by
  sorry

end CarmichaelShort
