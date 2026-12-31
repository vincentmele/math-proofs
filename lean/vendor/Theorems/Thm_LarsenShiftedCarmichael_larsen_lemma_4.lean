/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.larsen_lemma_4`, Prove2Me theorem be2a7778-be44-56b5-b511-2013ba544c43
  https://prove2.me/theorems/be2a7778-be44-56b5-b511-2013ba544c43
Statement by vincentmele, published 2026-12-26 21:53 UTC.
Proof used: accepted submission 7e349ec2-6581-40ec-93fe-68ea1e9252cf by vincentmele,
  submitted 2026-12-29 19:04 UTC, accepted 2026-12-29 19:06 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_larsen_lemma_4.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:53 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_4`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_larsen_lemma_4

namespace LarsenShiftedCarmichael

theorem larsen_lemma_4 :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      vaughanSum (x ^ ((1 : ℝ) / 6)) 0 x 0 (fun _ => 1) ≤ C * x * Real.log x ^ 4 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_4

end LarsenShiftedCarmichael
