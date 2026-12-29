/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.divisor_bound`, Prove2Me theorem 78a33fcd-7e8b-577a-8460-592a03fbc2be
  https://prove2.me/theorems/78a33fcd-7e8b-577a-8460-592a03fbc2be
Statement by vincentmele, published 2026-12-22 20:41 UTC.
Proof used: accepted submission 80de4827-a298-4e23-97e3-6df31a263dfa by vincentmele,
  submitted 2026-12-22 21:33 UTC, accepted 2026-12-22 21:34 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_divisor_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_divisor_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_divisor_bound
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem divisor_bound :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      (n.divisors.card : ℝ) ≤ Real.exp (C * Real.log n / Real.log (Real.log n)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_divisor_bound

end ABCarmichael
