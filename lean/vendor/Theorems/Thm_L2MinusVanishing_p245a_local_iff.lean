/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_local_iff`, Prove2Me theorem e2d2fae9-99eb-5b80-a417-3255c9591f6b
  https://prove2.me/theorems/e2d2fae9-99eb-5b80-a417-3255c9591f6b
Statement by vincentmele, published 2026-12-27 01:19 UTC.
Proof used: accepted submission e7c1d32a-8dd1-43c1-bd0d-51fca5ac7160 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_local_iff.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_local_iff`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_local_iff
open Polynomial

namespace L2MinusVanishing

theorem p245a_local_iff (n p r : ℕ) (a b : ℤ) :
    LocalMinusTest n p r a b ↔
      (IsUnit (((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r)))) ∧ ¬ (p : ℤ) ∣ b ∧
        (X ^ 2 + C (a : ZMod (p ^ r)) * X + C (b : ZMod (p ^ r))) ∣ (X ^ n + X + C (a : ZMod (p ^ r)))) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_local_iff

end L2MinusVanishing
