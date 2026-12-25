import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210h_necessity
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210h_necessity (m n : ℕ) (hm : 1 ≤ m) (hn : 1 < n)
    (hc : ShuniaWilliams.IsCarmichaelOfOrder m n) : HoweCriterion m n := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210h_necessity

end HigherCarmichael
