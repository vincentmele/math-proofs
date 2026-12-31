/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_lc_liminf`, Prove2Me theorem cf598fe4-0382-5b0c-9b1a-015d23ecd62b
  https://prove2.me/theorems/cf598fe4-0382-5b0c-9b1a-015d23ecd62b
Statement by vincentmele, published 2026-12-30 22:22 UTC.
Proof used: accepted submission f8da160e-bbd0-4ec7-92d1-26342af924b0 by vincentmele,
  submitted 2026-12-30 22:41 UTC, accepted 2026-12-30 22:43 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_lc_liminf.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 22:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_liminf`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_lc_liminf

namespace LarsenShiftedCarmichael

theorem cor_lc_liminf (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (Nat.totient n : ℝ) / n < ε}.Infinite := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_liminf

end LarsenShiftedCarmichael
