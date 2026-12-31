/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_square_count`, Prove2Me theorem ac64dc8a-3bba-584d-a306-ff53354945d5
  https://prove2.me/theorems/ac64dc8a-3bba-584d-a306-ff53354945d5
Statement by vincentmele, published 2026-12-29 23:12 UTC.
Proof used: accepted submission a8430e5b-3e2b-4050-9534-94fa088075f5 by vincentmele,
  submitted 2026-12-29 23:21 UTC, accepted 2026-12-29 23:22 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_square_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_square_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_square_count

namespace LarsenShiftedCarmichael

theorem p246s_square_count (x z : ℝ) (hx : 0 ≤ x) (hz : 1 ≤ z) :
    ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p - 1) / 2}.ncard : ℝ) ≤
      x / z + 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_square_count

end LarsenShiftedCarmichael
