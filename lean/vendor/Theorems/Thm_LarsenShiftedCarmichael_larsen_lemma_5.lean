/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.larsen_lemma_5`, Prove2Me theorem 8311ef80-59b5-5189-baed-64363111c386
  https://prove2.me/theorems/8311ef80-59b5-5189-baed-64363111c386
Statement by vincentmele, published 2026-12-26 21:54 UTC.
Proof used: accepted submission 2c23d23c-f25b-4e54-996f-639226d89aad by vincentmele,
  submitted 2026-12-28 01:49 UTC, accepted 2026-12-28 01:52 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_larsen_lemma_5.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:54 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_5`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_larsen_lemma_5

namespace LarsenShiftedCarmichael

theorem larsen_lemma_5 (A : ℝ) (hA : 0 < A) :
    ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      vaughanSum (Real.log x ^ A) 0 x 0 (fun _ => 1) ≤ C * x / Real.log x ^ A := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_5

end LarsenShiftedCarmichael
