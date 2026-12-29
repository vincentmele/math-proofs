/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_field_count`, Prove2Me theorem 8e8ef222-ecf8-5e5c-be33-073b58788a5b
  https://prove2.me/theorems/8e8ef222-ecf8-5e5c-be33-073b58788a5b
Statement by vincentmele, published 2026-12-27 01:17 UTC.
Proof used: accepted submission bff444cb-a702-4086-83b7-7fb75307bc79 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_field_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:17 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_field_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_field_count
open Polynomial

namespace L2MinusVanishing

theorem p245a_field_count {k : Type} [Field k] [Finite k] (d : ℕ) :
    Nat.card {z : k // z ≠ 0 ∧ z ^ d = 1} = Nat.gcd (Nat.card k - 1) d := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_field_count

end L2MinusVanishing
