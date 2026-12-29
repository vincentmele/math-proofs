/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.classification`, Prove2Me theorem a874f61f-34a9-57b0-8e07-b555d572779a
  https://prove2.me/theorems/a874f61f-34a9-57b0-8e07-b555d572779a
Statement by vincentmele, published 2026-12-22 20:42 UTC.
Proof used: accepted submission ad1909f9-00f8-4167-84c2-ccabaa105537 by vincentmele,
  submitted 2026-12-23 06:25 UTC, accepted 2026-12-23 08:05 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_classification.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_classification`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_classification
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem classification :
    (∀ a b : ℤ, a ≠ 0 → b ≠ 0 → Odd a → Even b →
      ∀ n : ℕ, IsABCarmichael a b n → ¬ Nat.Coprime n b.natAbs) ∧
    (GRHStatement → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (Even a ∨ Odd b) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        T ^ (1 - beta0 - ε) ≤ countCoprime a b T ∧
        T ^ (1 - beta0 - ε) ≤ countPrimeTo a b (2 * a * b) T) := by
  p2m_close @P2MRelease.sol_ABCarmichael_classification

end ABCarmichael
