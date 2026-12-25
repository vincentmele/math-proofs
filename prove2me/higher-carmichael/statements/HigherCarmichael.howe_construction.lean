import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem howe_construction (m L n : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (hC : InHoweC m L n)
    (hnp : ¬ n.Prime) : IsRigidCarmichael m n := by sorry

end HigherCarmichael
