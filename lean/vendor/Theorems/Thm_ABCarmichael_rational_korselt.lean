/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.rational_korselt`, Prove2Me theorem 4e171d62-dec4-5c92-92c2-a3e84cabf1c1
  https://prove2.me/theorems/4e171d62-dec4-5c92-92c2-a3e84cabf1c1
Statement by vincentmele, published 2026-12-22 20:43 UTC.
Proof used: accepted submission 971ee1ea-307a-4e6f-8751-cf8fffadd9e0 by vincentmele,
  submitted 2026-12-23 06:26 UTC, accepted 2026-12-23 08:05 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_rational_korselt.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_rational_korselt`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_rational_korselt
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem rational_korselt (hGRH : GRHStatement) (α : ℚ) (hnum : α.num ≠ 0) (hden : 2 ≤ α.den)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
      ({N : ℕ | Squarefree N ∧ ¬ N.Prime ∧ IsKorseltNumber α N ∧
        Nat.Coprime N (α.num * α.den).natAbs ∧ (N : ℝ) ≤ T}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_rational_korselt

end ABCarmichael
