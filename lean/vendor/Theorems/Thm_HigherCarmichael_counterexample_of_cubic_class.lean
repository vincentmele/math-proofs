import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_counterexample_of_cubic_class
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem counterexample_of_cubic_class (n r c : ℕ) (hr : r.Prime) (hcr : c < r)
    (hc3 : c ^ 3 % r = 1) (hc1 : c ≠ 1) (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hp : ∀ p ∈ n.primeFactors, p % r = c ∧ (p ^ 3 - 1) ∣ (n - p)) :
    n % r = c ∧ IsAgrawalCounterexample r n := by p2m_close @P2MRelease.sol_HigherCarmichael_counterexample_of_cubic_class

end HigherCarmichael
