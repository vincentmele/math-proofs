import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_howe_construction
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem howe_construction (m L n : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (hC : InHoweC m L n)
    (hnp : ¬ n.Prime) : IsRigidCarmichael m n := by p2m_close @P2MRelease.sol_HigherCarmichael_howe_construction

end HigherCarmichael
