import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem howe_theorem_1 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 < n) (hnc : ¬ n.Prime) :
    ShuniaWilliams.IsCarmichaelOfOrder m n ↔ HoweCriterion m n := by sorry

end HigherCarmichael
