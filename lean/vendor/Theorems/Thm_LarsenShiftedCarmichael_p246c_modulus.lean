/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246c_modulus`, Prove2Me theorem 5a2a7a93-15d2-59f5-af32-be12017c7489
  https://prove2.me/theorems/5a2a7a93-15d2-59f5-af32-be12017c7489
Statement by vincentmele, published 2026-12-28 01:07 UTC.
Proof used: accepted submission 353098b4-abd5-472a-9790-78b42855538c by vincentmele,
  submitted 2026-12-28 01:12 UTC, accepted 2026-12-28 01:13 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246c_modulus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-28 01:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_modulus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246c_modulus

namespace LarsenShiftedCarmichael

theorem p246c_modulus (a : ℤ) (ha : a = 1 ∨ a = -1) (p₂ p₃ : ℕ) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (hne : p₂ ≠ p₃)
    (hp₂ : 3 ≤ p₂) (hp₃ : 3 ≤ p₃) :
    multModulus a (p₂ * p₃) = Nat.lcm (halfShift a p₂) (halfShift a p₃) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_modulus

end LarsenShiftedCarmichael
