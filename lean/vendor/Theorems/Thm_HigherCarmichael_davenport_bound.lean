import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_davenport_bound
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem davenport_bound {G : Type} [CommGroup G] [Fintype G] (k : ℕ)
    (hk : (Monoid.exponent G : ℝ) * (1 + Real.log (Fintype.card G)) ≤ (k : ℝ)) (s : Fin k → G) :
    ∃ I : Finset (Fin k), I.Nonempty ∧ ∏ i ∈ I, s i = 1 := by p2m_close @P2MRelease.sol_HigherCarmichael_davenport_bound

end HigherCarmichael
