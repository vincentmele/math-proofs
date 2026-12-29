/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244i_large_prime`, Prove2Me theorem bc50bbbb-1792-52ca-911c-da76a5d2157d
  https://prove2.me/theorems/bc50bbbb-1792-52ca-911c-da76a5d2157d
Statement by vincentmele, published 2026-12-27 13:04 UTC.
Proof used: accepted submission 9b589820-a194-4ca8-a82a-61118c98d8df by vincentmele,
  submitted 2026-12-27 13:20 UTC, accepted 2026-12-27 13:22 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244i_large_prime.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244i_large_prime`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244i_large_prime

namespace GP2aLowerHalf

theorem p244i_large_prime (x s : ℝ) (hx : 1 ≤ x) (h2 : 2 ≤ x ^ s) :
    ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℝ) ≤ x ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ x ^ s < (p : ℝ)}.ncard : ℝ) ≤ 2 * x ^ (1 - s) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244i_large_prime

end GP2aLowerHalf
