/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246l_l6unique`, Prove2Me theorem 2c0235df-cf74-5b4a-83f6-dfce256bda04
  https://prove2.me/theorems/2c0235df-cf74-5b4a-83f6-dfce256bda04
Statement by vincentmele, published 2026-12-29 16:48 UTC.
Proof used: accepted submission d02b0a87-6430-4e40-9bce-8655392fbffb by vincentmele,
  submitted 2026-12-29 16:50 UTC, accepted 2026-12-29 16:51 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246l_l6unique.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 16:48 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246l_l6unique`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246l_l6unique

namespace LarsenShiftedCarmichael

theorem p246l_l6unique :
    ∃ c₅ K : ℝ, 0 < c₅ ∧ 0 ≤ K ∧
      ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (χ : DirichletCharacter ℂ q)
        (χ' : DirichletCharacter ℂ q'), χ.IsPrimitive → χ'.IsPrimitive → χ ≠ 1 → χ' ≠ 1 →
        ∀ β β' : ℝ, DirichletCharacter.LFunction χ (β : ℂ) = 0 →
          DirichletCharacter.LFunction χ' (β' : ℂ) = 0 →
          1 - c₅ / (Real.log ((q : ℝ) * q') + K) ≤ β →
          1 - c₅ / (Real.log ((q : ℝ) * q') + K) ≤ β' → q = q' := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246l_l6unique

end LarsenShiftedCarmichael
