/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.count_of_supply`, Prove2Me theorem 6bcb867b-3ef4-5ed9-a1a8-d74d5ff10240
  https://prove2.me/theorems/6bcb867b-3ef4-5ed9-a1a8-d74d5ff10240
Statement by vincentmele, published 2026-12-22 20:42 UTC.
Proof used: accepted submission 1fbc1f88-1472-4d15-a9e4-8f260eb5ac67 by vincentmele,
  submitted 2026-12-23 06:22 UTC, accepted 2026-12-23 06:23 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_count_of_supply.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_count_of_supply`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_count_of_supply
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem count_of_supply (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ α : ℝ, 0 < α → α < 1 / 2 → Supply 1 a b.natAbs α →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤ countCoprime a b T) ∧
    ((∀ α : ℝ, 0 < α → α < 1 → Supply 1 a b.natAbs α) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - ε) ≤ countCoprime a b T) := by
  p2m_close @P2MRelease.sol_ABCarmichael_count_of_supply

end ABCarmichael
