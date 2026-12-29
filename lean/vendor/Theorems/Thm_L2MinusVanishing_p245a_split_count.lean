/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_split_count`, Prove2Me theorem 98e5d729-53e0-55d3-9bd5-b2c43caf4274
  https://prove2.me/theorems/98e5d729-53e0-55d3-9bd5-b2c43caf4274
Statement by vincentmele, published 2026-12-27 01:36 UTC.
Proof used: accepted submission 06212e61-bfbf-4b4c-b7bc-351f1a38a941 by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:07 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_split_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_split_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_split_count
open Polynomial

namespace L2MinusVanishing

open Classical in
theorem p245a_split_count (p r n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n) :
    2 * (Finset.univ.filter fun xy : ZMod (p ^ r) × ZMod (p ^ r) =>
      IsUnit (xy.1 ^ 2 - 4 * xy.2) ∧
      IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) (xy.1 ^ 2 - 4 * xy.2)) ∧ IsUnit xy.2 ∧
      (X ^ 2 + C xy.1 * X + C xy.2) ∣ (X ^ n + X + C xy.1)).card + Nat.gcd (n - 1) (p - 1) =
      Nat.gcd (n ^ 2 - 1) (p - 1) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_split_count

end L2MinusVanishing
