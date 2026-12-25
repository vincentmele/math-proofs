import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem frobenius_type_properties (n : ℕ) (h : IsFrobeniusType n) :
    ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧ ¬ IsRigidCarmichael 3 n ∧
      ShuniaWilliams.IsWilliamsNumber n := by sorry

end HigherCarmichael
