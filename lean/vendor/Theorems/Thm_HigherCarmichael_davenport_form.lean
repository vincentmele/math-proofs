import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_davenport_form
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem davenport_form
    (h : ∀ N : ℕ, ∃ L : ℕ, N ≤ L ∧
      2 * (Monoid.exponent (ZMod L)ˣ : ℝ) * (1 + Real.log (Nat.totient L)) <
        ({p : ℕ | InHoweP 3 L p}.ncard : ℝ)) :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ IsRigidCarmichael 3 n := by p2m_close @P2MRelease.sol_HigherCarmichael_davenport_form

end HigherCarmichael
