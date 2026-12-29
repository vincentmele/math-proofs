/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_inert_count`, Prove2Me theorem 44c0210d-4958-564c-a40a-f379e496f50b
  https://prove2.me/theorems/44c0210d-4958-564c-a40a-f379e496f50b
Statement by vincentmele, published 2026-12-27 01:31 UTC.
Proof used: accepted submission 4849fb71-b418-47d6-a0c8-000914ec9ff5 by vincentmele,
  submitted 2026-12-27 02:12 UTC, accepted 2026-12-27 02:15 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_inert_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_inert_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_inert_count
open Polynomial

namespace L2MinusVanishing

open Classical in
theorem p245a_inert_count (p r n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n) :
    2 * (Finset.univ.filter fun xy : ZMod (p ^ r) × ZMod (p ^ r) =>
      IsUnit (xy.1 ^ 2 - 4 * xy.2) ∧
      ¬ IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) (xy.1 ^ 2 - 4 * xy.2)) ∧ IsUnit xy.2 ∧
      (X ^ 2 + C xy.1 * X + C xy.2) ∣ (X ^ n + X + C xy.1)).card + Nat.gcd (n - 1) (p - 1) =
      Nat.gcd (p ^ 2 - 1) (n - p) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_inert_count

end L2MinusVanishing
