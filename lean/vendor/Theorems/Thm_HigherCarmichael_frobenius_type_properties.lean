import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_frobenius_type_properties
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem frobenius_type_properties (n : ℕ) (h : IsFrobeniusType n) :
    ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧ ¬ IsRigidCarmichael 3 n ∧
      ShuniaWilliams.IsWilliamsNumber n := by p2m_close @P2MRelease.sol_HigherCarmichael_frobenius_type_properties

end HigherCarmichael
