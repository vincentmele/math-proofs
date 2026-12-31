/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246m_dyadic`, Prove2Me theorem 6edd2dd7-5235-53fd-a63e-d1696d95a758
  https://prove2.me/theorems/6edd2dd7-5235-53fd-a63e-d1696d95a758
Statement by vincentmele, published 2026-12-29 17:45 UTC.
Proof used: accepted submission 34bab1eb-a37d-468c-8212-ca4915322a8b by vincentmele,
  submitted 2026-12-29 17:54 UTC, accepted 2026-12-29 17:55 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246m_dyadic.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_dyadic`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246m_dyadic

namespace LarsenShiftedCarmichael

theorem p246m_dyadic :
    ∃ c z₀ : ℝ, 0 < c ∧ ∀ z : ℝ, z₀ ≤ z →
      c * z / Real.log z ≤ ({p : ℕ | p.Prime ∧ z / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_dyadic

end LarsenShiftedCarmichael
