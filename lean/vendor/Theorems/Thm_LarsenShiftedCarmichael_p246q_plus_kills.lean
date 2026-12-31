/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246q_plus_kills`, Prove2Me theorem e90baf7d-51a2-5cc7-b72e-202695590a0b
  https://prove2.me/theorems/e90baf7d-51a2-5cc7-b72e-202695590a0b
Statement by vincentmele, published 2026-12-30 22:24 UTC.
Proof used: accepted submission bfb32bb9-191e-43e1-b643-ba5c9ab810a3 by vincentmele,
  submitted 2026-12-30 22:30 UTC, accepted 2026-12-30 22:33 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246q_plus_kills.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 22:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_plus_kills`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246q_plus_kills

namespace LarsenShiftedCarmichael

theorem p246q_plus_kills : ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∃ Y₀ : ℕ, ∀ Y Z : ℕ, Y₀ ≤ Y → Y ≤ Z →
    (Z : ℝ) ≤ (Y : ℝ) ^ (1 + η) →
    ({p : ℕ | p.Prime ∧ Z < p ∧ p ≤ 2 * Z ∧ ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p + 1}.ncard : ℝ) ≤
      C * η * Z / Real.log Z := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_plus_kills

end LarsenShiftedCarmichael
