/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_harmonic`, Prove2Me theorem 6e7b603b-f4e3-590e-a901-712c82a2d854
  https://prove2.me/theorems/6e7b603b-f4e3-590e-a901-712c82a2d854
Statement by vincentmele, published 2026-12-30 00:44 UTC.
Proof used: accepted submission d829e579-e755-46ff-b561-282fd1f3877d by vincentmele,
  submitted 2026-12-30 01:01 UTC, accepted 2026-12-30 01:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_harmonic.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_harmonic`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_harmonic

namespace LarsenShiftedCarmichael

theorem p246r_harmonic (y Y : ℝ) (hy : 1 ≤ y) (hY : 0 ≤ Y) (ℓ : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ)
    (C : Finset ℕ) :
    ∑ q ∈ Q.filter (fun q => C ⊆ ((q - 1) / 2).primeFactors),
        ∏ p ∈ ((q - 1) / 2).primeFactors \ C, (Y / p) ≤ Y ^ (ℓ - C.card) * (1 + Real.log y) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_harmonic

end LarsenShiftedCarmichael
