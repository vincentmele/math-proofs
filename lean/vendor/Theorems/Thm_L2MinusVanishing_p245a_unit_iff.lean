/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_unit_iff`, Prove2Me theorem 3499c62d-2574-5619-9acb-07d4b534f292
  https://prove2.me/theorems/3499c62d-2574-5619-9acb-07d4b534f292
Statement by vincentmele, published 2026-12-27 01:24 UTC.
Proof used: accepted submission d6af2249-8216-4272-ab23-a3337a6abd28 by vincentmele,
  submitted 2026-12-27 01:46 UTC, accepted 2026-12-27 01:49 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_unit_iff.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_unit_iff`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_unit_iff
open Polynomial

namespace L2MinusVanishing

theorem p245a_unit_iff (p r : ℕ) (hp : p.Prime) (hr : r ≠ 0) (y : ZMod (p ^ r)) :
    IsUnit y ↔ ZMod.castHom (dvd_pow_self p hr) (ZMod p) y ≠ 0 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_unit_iff

end L2MinusVanishing
