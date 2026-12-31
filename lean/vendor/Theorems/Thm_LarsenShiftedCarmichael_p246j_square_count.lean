/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246j_square_count`, Prove2Me theorem 770790ba-b26c-5d04-a27a-ec30091996f4
  https://prove2.me/theorems/770790ba-b26c-5d04-a27a-ec30091996f4
Statement by vincentmele, published 2026-12-30 18:04 UTC.
Proof used: accepted submission 19613a8f-6cf2-4d37-a1df-429831aba279 by vincentmele,
  submitted 2026-12-30 18:10 UTC, accepted 2026-12-30 18:12 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246j_square_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_square_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246j_square_count

namespace LarsenShiftedCarmichael

theorem p246j_square_count (x z : ℝ) (hx : 0 ≤ x) (hz : 1 ≤ z) :
    ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p + 1) / 2}.ncard : ℝ) ≤
      (x + 1) / z := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_square_count

end LarsenShiftedCarmichael
