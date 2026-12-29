/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_range_card`, Prove2Me theorem b0c84210-d2fc-53b9-89f7-ad5d4e6f7e57
  https://prove2.me/theorems/b0c84210-d2fc-53b9-89f7-ad5d4e6f7e57
Statement by vincentmele, published 2026-12-27 01:21 UTC.
Proof used: accepted submission 5fccff48-bf55-40a0-8336-53a71c503297 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_range_card.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_range_card`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_range_card
open Polynomial

namespace L2MinusVanishing

theorem p245a_range_card (N : ℕ) [NeZero N] (P : ZMod N → ZMod N → Prop)
    [DecidablePred fun ab : ℕ × ℕ => P (ab.1 : ZMod N) (ab.2 : ZMod N)]
    [DecidablePred fun xy : ZMod N × ZMod N => P xy.1 xy.2] :
    ((Finset.range N ×ˢ Finset.range N).filter fun ab : ℕ × ℕ => P (ab.1 : ZMod N) (ab.2 : ZMod N)).card =
      ((Finset.univ : Finset (ZMod N × ZMod N)).filter fun xy => P xy.1 xy.2).card := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_range_card

end L2MinusVanishing
