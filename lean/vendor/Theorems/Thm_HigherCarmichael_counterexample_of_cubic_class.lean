/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.counterexample_of_cubic_class`, Prove2Me theorem a2142835-0c67-5f1c-bfa5-228c182ec228
  https://prove2.me/theorems/a2142835-0c67-5f1c-bfa5-228c182ec228
Statement by vincentmele, published 2026-12-24 16:24 UTC.
Proof used: accepted submission 87199528-bad1-47ab-914d-0b425a16843a by vincentmele,
  submitted 2026-12-24 16:46 UTC, accepted 2026-12-24 16:47 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_counterexample_of_cubic_class.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_counterexample_of_cubic_class`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
