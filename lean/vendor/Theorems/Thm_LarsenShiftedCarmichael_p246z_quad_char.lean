/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_quad_char`, Prove2Me theorem 01c2a06f-3104-576c-b9c7-d0de1c76e510
  https://prove2.me/theorems/01c2a06f-3104-576c-b9c7-d0de1c76e510
Statement by vincentmele, published 2026-12-30 03:04 UTC.
Proof used: accepted submission d85136c1-14df-4dbc-ae9c-ccb51883291c by vincentmele,
  submitted 2026-12-30 03:05 UTC, accepted 2026-12-30 03:07 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_quad_char.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_char`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_quad_char

namespace LarsenShiftedCarmichael

theorem p246z_quad_char (m : ℕ) (hm : Odd m) (χ : (ZMod m)ˣ →* ℤˣ) :
    ∃ q : ℕ, q ∣ m ∧ Squarefree q ∧ (χ ≠ 1 → 1 < q) ∧
      ∀ u : (ZMod m)ˣ, (χ u : ℤ) = jacobiSym ((u : ZMod m).val : ℤ) q := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_char

end LarsenShiftedCarmichael
