/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246y_sqmod`, Prove2Me theorem 26894f41-3201-5349-8469-46a51317da93
  https://prove2.me/theorems/26894f41-3201-5349-8469-46a51317da93
Statement by vincentmele, published 2026-12-29 22:59 UTC.
Proof used: accepted submission ca69f6ab-76ec-4ca5-b602-ef248c16edd8 by vincentmele,
  submitted 2026-12-29 23:00 UTC, accepted 2026-12-29 23:01 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246y_sqmod.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 22:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246y_sqmod`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246y_sqmod

namespace LarsenShiftedCarmichael

theorem p246y_sqmod (M : ℕ) (hM : Odd M) (u : ℤ)
    (hu : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → jacobiSym u ℓ = 1) : IsSquare ((u : ZMod M)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246y_sqmod

end LarsenShiftedCarmichael
