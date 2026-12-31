/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246q_kills`, Prove2Me theorem b2b29511-6455-561f-ae2e-bbb5b07e642a
  https://prove2.me/theorems/b2b29511-6455-561f-ae2e-bbb5b07e642a
Statement by vincentmele, published 2026-12-29 21:42 UTC.
Proof used: accepted submission 30f52cc1-0da7-4a2d-a7d8-4861fec5b4a3 by vincentmele,
  submitted 2026-12-29 21:46 UTC, accepted 2026-12-29 21:49 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246q_kills.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_kills`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246q_kills

namespace LarsenShiftedCarmichael

theorem p246q_kills : ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∃ Y₀ : ℕ, ∀ Y Z : ℕ, Y₀ ≤ Y → Y ≤ Z →
    (Z : ℝ) ≤ (Y : ℝ) ^ (1 + η) →
    ({p : ℕ | p.Prime ∧ Z < p ∧ p ≤ 2 * Z ∧ ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p - 1}.ncard : ℝ) ≤
      C * η * Z / Real.log Z := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_kills

end LarsenShiftedCarmichael
