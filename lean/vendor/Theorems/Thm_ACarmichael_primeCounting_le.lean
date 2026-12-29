/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ACarmichael.primeCounting_le`, Prove2Me theorem 4201c475-f42e-57d2-8984-a2164c09553b
  https://prove2.me/theorems/4201c475-f42e-57d2-8984-a2164c09553b
Statement by vincentmele, published 2026-12-22 15:43 UTC.
Proof used: accepted submission 6395a7cf-5968-4c8b-bbd4-6438f5145aae by vincentmele,
  submitted 2026-12-22 15:59 UTC, accepted 2026-12-22 15:59 UTC;
  its module is `vendor/Proofs/Sol_ACarmichael_primeCounting_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 15:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ACarmichael_primeCounting_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_primeCounting_le
open Real Filter
open scoped Topology

namespace ACarmichael

theorem primeCounting_le : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
    (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ C * y / Real.log y := by
  p2m_close @P2MRelease.sol_ACarmichael_primeCounting_le

end ACarmichael
