/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246j_sqmult_d`, Prove2Me theorem 15b28d0e-9af4-51df-965a-1cde3afdc46e
  https://prove2.me/theorems/15b28d0e-9af4-51df-965a-1cde3afdc46e
Statement by vincentmele, published 2026-12-30 18:16 UTC.
Proof used: accepted submission f3c88519-5728-4f1d-b858-65ff0d204fc3 by vincentmele,
  submitted 2026-12-30 18:24 UTC, accepted 2026-12-30 18:26 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246j_sqmult_d.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_d`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246j_sqmult_d

namespace LarsenShiftedCarmichael

theorem p246j_sqmult_d (s : ℤ) (hs : Odd s) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ SquareMultiplier 1 (-3 * s ^ 2) (p₁ * p₂) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_d

end LarsenShiftedCarmichael
