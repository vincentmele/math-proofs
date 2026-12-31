/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_every_b`, Prove2Me theorem 1d95a077-c575-5c7c-b040-0f671949140d
  https://prove2.me/theorems/1d95a077-c575-5c7c-b040-0f671949140d
Statement by vincentmele, published 2026-12-30 18:00 UTC.
Proof used: accepted submission 111bb74e-c692-4ca0-855a-8603b83bfdb9 by vincentmele,
  submitted 2026-12-30 18:32 UTC, accepted 2026-12-30 18:34 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_every_b.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_every_b`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_every_b

namespace LarsenShiftedCarmichael

theorem cor_every_b (a b : ℤ) (ha : a = 1 ∨ a = -1) :
    {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs}.Infinite ↔ Odd b := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_every_b

end LarsenShiftedCarmichael
