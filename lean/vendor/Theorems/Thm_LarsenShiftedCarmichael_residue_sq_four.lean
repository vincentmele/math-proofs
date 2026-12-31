/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.residue_sq_four`, Prove2Me theorem 3e862f75-8083-550a-bd93-1721e1d87d0d
  https://prove2.me/theorems/3e862f75-8083-550a-bd93-1721e1d87d0d
Statement by vincentmele, published 2026-12-30 22:21 UTC.
Proof used: accepted submission 47f3e4c1-640d-4d8b-a80e-796aea59cbd0 by vincentmele,
  submitted 2026-12-30 22:26 UTC, accepted 2026-12-30 22:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_residue_sq_four.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 22:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_residue_sq_four`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_residue_sq_four

namespace LarsenShiftedCarmichael

theorem residue_sq_four (a b : ℤ) (P : ℕ) (hM : 0 < multModulus a P) (a₀ : ℤ)
    (ha₀ : (a₀ : ZMod (multModulus a P)) ^ 2 =
      (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹)
    (hodd : ¬ Odd (orderOf ((b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹))) :
    4 ∣ Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_residue_sq_four

end LarsenShiftedCarmichael
