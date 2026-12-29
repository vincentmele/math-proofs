/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210s_asymptotics`, Prove2Me theorem ae315037-c0da-582d-9150-e576e0114cb8
  https://prove2.me/theorems/ae315037-c0da-582d-9150-e576e0114cb8
Statement by vincentmele, published 2026-12-24 17:07 UTC.
Proof used: accepted submission a879ab52-75b2-440c-9155-02dc3c0cb1e1 by vincentmele,
  submitted 2026-12-24 17:08 UTC, accepted 2026-12-24 17:08 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210s_asymptotics.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210s_asymptotics`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210s_asymptotics
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210s_asymptotics (u v : ℝ) (hv : 1 < v) (hvu : v < u) (h1 : 1 / 2 < v / u - 1 / v)
    (h2 : 2 < 3 * v / u - 1 / v) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ y : ℝ in atTop,
      (2 * y ^ u) ^ (1 / 2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y) + Real.log (2 * y ^ u))
        * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ≤ y ^ v ∧
      (2 * y ^ u) ^ (2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y))
        * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ^ 3 ≤ y ^ (3 * v) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210s_asymptotics

end HigherCarmichael
