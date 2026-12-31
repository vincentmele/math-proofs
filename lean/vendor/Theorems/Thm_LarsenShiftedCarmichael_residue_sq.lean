/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.residue_sq`, Prove2Me theorem cb39bdb7-faa9-563b-a653-e4c30a19d34f
  https://prove2.me/theorems/cb39bdb7-faa9-563b-a653-e4c30a19d34f
Statement by vincentmele, published 2026-12-30 17:56 UTC.
Proof used: accepted submission 3e2592ca-d33d-476d-a0d8-c1cff4f1fa4d by vincentmele,
  submitted 2026-12-30 18:09 UTC, accepted 2026-12-30 18:10 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_residue_sq.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 17:56 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_residue_sq`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_residue_sq

namespace LarsenShiftedCarmichael

theorem residue_sq (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (P : ℕ)
    (hP : SquareMultiplier a b P) :
    ∃ a₀ : ℤ,
      (a₀ : ZMod (multModulus a P)) ^ 2 =
          (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹ ∧
        a₀ ≡ a + 2 [ZMOD 4] ∧ Int.gcd (a₀ - a) (4 * multModulus a P : ℕ) = 2 ∧
        Int.gcd a₀ (4 * multModulus a P : ℕ) = 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_residue_sq

end LarsenShiftedCarmichael
