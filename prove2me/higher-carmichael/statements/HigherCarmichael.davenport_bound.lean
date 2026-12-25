import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem davenport_bound {G : Type} [CommGroup G] [Fintype G] (k : ℕ)
    (hk : (Monoid.exponent G : ℝ) * (1 + Real.log (Fintype.card G)) ≤ (k : ℝ)) (s : Fin k → G) :
    ∃ I : Finset (Fin k), I.Nonempty ∧ ∏ i ∈ I, s i = 1 := by sorry

end HigherCarmichael
