/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_class_count`, Prove2Me theorem 326e213c-3390-5261-bd50-3cea01458146
  https://prove2.me/theorems/326e213c-3390-5261-bd50-3cea01458146
Statement by vincentmele, published 2026-12-29 23:11 UTC.
Proof used: accepted submission df7c8085-59de-47ed-825b-44636d0af5ea by vincentmele,
  submitted 2026-12-29 23:18 UTC, accepted 2026-12-29 23:18 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_class_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:11 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_class_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_class_count

namespace LarsenShiftedCarmichael

theorem p246s_class_count (W : ℕ) (hW : 0 < W) :
    ∃ C : ℝ, ∀ a : ℕ, Nat.Coprime a W → ∀ t : ℝ, 2 ≤ t →
      |((((Finset.range (⌊t⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD W])).card : ℕ) : ℝ) -
        (∫ s in (2 : ℝ)..t, 1 / Real.log s) / (Nat.totient W : ℝ)| ≤ C * t / Real.log t ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_class_count

end LarsenShiftedCarmichael
