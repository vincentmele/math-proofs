/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186t_corebig`, Prove2Me theorem 4fd1f5a0-72f4-53ca-a1c9-d6af0f9df2e3
  https://prove2.me/theorems/4fd1f5a0-72f4-53ca-a1c9-d6af0f9df2e3
Statement by vincentmele, published 2026-12-23 09:04 UTC.
Proof used: accepted submission 8774d338-97d4-4975-b3df-8dae024234d4 by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:09 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186t_corebig.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 09:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186t_corebig`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186t_corebig

namespace ABCarmichael

theorem p186t_corebig (N : ℕ) (hN : 32400 ≤ N) :
    ∃ Q : ℝ, 1 ≤ Q ∧
      1 / (∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q))) + Q / 3 + 3 ≤
      2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186t_corebig

end ABCarmichael
