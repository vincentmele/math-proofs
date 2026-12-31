/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246q_key`, Prove2Me theorem 4c5307ec-bf46-5719-a4f1-7b3aca70d284
  https://prove2.me/theorems/4c5307ec-bf46-5719-a4f1-7b3aca70d284
Statement by vincentmele, published 2026-12-29 21:43 UTC.
Proof used: accepted submission da833a1f-8c49-42b8-a0ce-a502e1c49c6e by vincentmele,
  submitted 2026-12-29 21:52 UTC, accepted 2026-12-29 21:54 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246q_key.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_key`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246q_key

namespace LarsenShiftedCarmichael

theorem p246q_key (M : ℝ) (hM : 0 < M) : ∃ δ : ℝ, 0 < δ ∧ ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 ≤ q) →
    (∀ q ∈ S, ∀ q' ∈ S, ¬ q ∣ q' - 1) → ∑ q ∈ S, 1 / ((q : ℝ) - 1) ≤ M →
    ∃ T : Finset ℕ, Disjoint S T ∧ (∀ q ∈ T, q.Prime ∧ 3 ≤ q) ∧
      (∀ q ∈ S ∪ T, ∀ q' ∈ S ∪ T, ¬ q ∣ q' - 1) ∧ δ ≤ ∑ q ∈ T, 1 / ((q : ℝ) - 1) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_key

end LarsenShiftedCarmichael
