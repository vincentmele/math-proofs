/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210c_few`, Prove2Me theorem cf464f8b-4b6d-52cb-8f40-0eb0a7d04ea2
  https://prove2.me/theorems/cf464f8b-4b6d-52cb-8f40-0eb0a7d04ea2
Statement by vincentmele, published 2026-12-24 17:03 UTC.
Proof used: accepted submission 54020203-feef-4d9a-9586-e7b1406acae3 by vincentmele,
  submitted 2026-12-24 17:07 UTC, accepted 2026-12-24 17:08 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210c_few.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210c_few`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210c_few
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_few (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ M : ℕ, M ≠ 0 → (M : ℝ) ≤ x ^ 5 →
      (4 : ℝ) ^ M.primeFactors.card ≤ x ^ ε := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210c_few

end HigherCarmichael
