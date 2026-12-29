/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186t_coreblk`, Prove2Me theorem 2b677bad-57d1-5b69-83ca-5e6aaaedf508
  https://prove2.me/theorems/2b677bad-57d1-5b69-83ca-5e6aaaedf508
Statement by vincentmele, published 2026-12-23 09:04 UTC.
Proof used: accepted submission 1f3f58ca-914a-4b5a-aad9-15fc517bd190 by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:08 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186t_coreblk.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 09:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186t_coreblk`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186t_coreblk

namespace ABCarmichael

theorem p186t_coreblk (N : ℕ) (h1 : 200 ≤ N) (h2 : N ≤ 32399) :
    ∃ Q : ℝ, 1 ≤ Q ∧
      1 / (∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q))) + Q / 3 + 3 ≤
      2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186t_coreblk

end ABCarmichael
