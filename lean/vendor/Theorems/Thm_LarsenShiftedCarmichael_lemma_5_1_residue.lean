/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_5_1_residue`, Prove2Me theorem 83913df0-275e-5e0d-adab-2baca4bd39c4
  https://prove2.me/theorems/83913df0-275e-5e0d-adab-2baca4bd39c4
Statement by vincentmele, published 2026-12-26 22:06 UTC.
Proof used: accepted submission cccd1c4f-5275-4bc8-9df7-63f91b448ee8 by vincentmele,
  submitted 2026-12-28 01:17 UTC, accepted 2026-12-28 01:18 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_5_1_residue.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 22:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_5_1_residue`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_5_1_residue

namespace LarsenShiftedCarmichael

theorem lemma_5_1_residue (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (P : ℕ)
    (hP : AdmissibleMultiplier a b P) :
    ∃ a₀ : ℤ,
      (a₀ : ZMod (multModulus a P)) ^ 2 =
          (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹ ∧
        a₀ ≡ a + 2 [ZMOD 4] ∧ Int.gcd (a₀ - a) (4 * multModulus a P : ℕ) = 2 ∧
        Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P))) % 4 = 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_5_1_residue

end LarsenShiftedCarmichael
