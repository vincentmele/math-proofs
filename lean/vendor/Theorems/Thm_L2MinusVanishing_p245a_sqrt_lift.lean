/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_sqrt_lift`, Prove2Me theorem 1973f957-81e5-5cb9-87da-b0fcb106a83d
  https://prove2.me/theorems/1973f957-81e5-5cb9-87da-b0fcb106a83d
Statement by vincentmele, published 2026-12-27 01:23 UTC.
Proof used: accepted submission 9f0998b5-0d01-4718-a004-8a8bdfcfbf72 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_sqrt_lift.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_sqrt_lift`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_sqrt_lift
open Polynomial

namespace L2MinusVanishing

theorem p245a_sqrt_lift (p r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hr : r ≠ 0) (y : ZMod (p ^ r)) (hy : IsUnit y)
    (hsq : IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) y)) : IsSquare y := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_sqrt_lift

end L2MinusVanishing
