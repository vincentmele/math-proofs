/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246m_exc`, Prove2Me theorem 1d1d7aca-4961-5800-a8e2-d23ad7ee7b02
  https://prove2.me/theorems/1d1d7aca-4961-5800-a8e2-d23ad7ee7b02
Statement by vincentmele, published 2026-12-29 17:43 UTC.
Proof used: accepted submission 07a31e5a-494a-4c8d-a945-fd5ec0f1aaf1 by vincentmele,
  submitted 2026-12-29 17:47 UTC, accepted 2026-12-29 17:48 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246m_exc.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_exc`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246m_exc

namespace LarsenShiftedCarmichael

theorem p246m_exc (x ε : ℝ) (p K : ℕ) (b : ℤ) (hx : 1 ≤ x) (hε : 0 < ε) (hxε : 2 ≤ x ^ ε)
    (hp : p.Prime) :
    ∃ T : Finset ℕ, (∀ k ∈ T, 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ) ∧ 1 < k ∧ ¬ p ∣ k ∧ Squarefree k) ∧
      ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
        (T.card : ℝ) + 1 + x / p + 2 * x / x ^ ε := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_exc

end LarsenShiftedCarmichael
