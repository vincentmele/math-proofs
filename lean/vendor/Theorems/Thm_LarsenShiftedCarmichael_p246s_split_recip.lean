/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_split_recip`, Prove2Me theorem c7369ab0-756e-51ad-8e3a-990c4d7067a0
  https://prove2.me/theorems/c7369ab0-756e-51ad-8e3a-990c4d7067a0
Statement by vincentmele, published 2026-12-29 23:13 UTC.
Proof used: accepted submission 63151bae-0b6d-4231-a230-fb8e50160fd9 by vincentmele,
  submitted 2026-12-29 23:26 UTC, accepted 2026-12-29 23:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_split_recip.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_split_recip`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_split_recip

namespace LarsenShiftedCarmichael

theorem p246s_split_recip (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ E : ℝ, ∀ T : ℕ, 3 ≤ T →
      ∑ p ∈ (Finset.range (T + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ W ∧ jacobiSym v p = 1), (1 : ℝ) / p ≤
        Real.log (Real.log T) / 2 + E := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_split_recip

end LarsenShiftedCarmichael
