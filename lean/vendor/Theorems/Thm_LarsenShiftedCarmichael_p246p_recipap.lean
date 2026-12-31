/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246p_recipap`, Prove2Me theorem f02f7ab0-a796-5945-a276-c37e80231ec7
  https://prove2.me/theorems/f02f7ab0-a796-5945-a276-c37e80231ec7
Statement by vincentmele, published 2026-12-29 18:25 UTC.
Proof used: accepted submission 09c0a6ca-29a8-46c5-a049-00ed8c57cf55 by vincentmele,
  submitted 2026-12-29 18:26 UTC, accepted 2026-12-29 18:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246p_recipap.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_recipap`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246p_recipap

namespace LarsenShiftedCarmichael

theorem p246p_recipap :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T → ∀ z w : ℝ, (2 : ℝ) ^ (2 * T + 2) ≤ z → z ≤ w →
      ∑ ℓ ∈ (Finset.range (⌊w⌋₊ + 1)).filter
          (fun ℓ : ℕ => ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD 2 ^ T]), (1 : ℝ) / ℓ ≤
        C / 2 ^ T * (Real.log (Real.log w / Real.log z) + 1) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_recipap

end LarsenShiftedCarmichael
