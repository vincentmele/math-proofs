/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245b_uv_basic`, Prove2Me theorem b7980244-d0a5-5b61-8cd4-978bda4bb8fd
  https://prove2.me/theorems/b7980244-d0a5-5b61-8cd4-978bda4bb8fd
Statement by vincentmele, published 2026-12-27 01:25 UTC.
Proof used: accepted submission 580712c5-15d3-4764-9e7d-b0445f801570 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245b_uv_basic.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245b_uv_basic`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245b_uv_basic

namespace L2MinusVanishing

theorem p245b_uv_basic (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    2 * uP n p = (AP n p : ℤ) - aP n p ∧ 2 * vP n p = (GP n p : ℤ) - aP n p ∧
      0 ≤ uP n p ∧ 0 ≤ vP n p := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245b_uv_basic

end L2MinusVanishing
