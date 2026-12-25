import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem carmichael_iff_one_one (n : ℕ) : IsCarmichael n ↔ ABCarmichael.IsABCarmichael 1 1 n := by
  sorry

end CarmichaelShort
