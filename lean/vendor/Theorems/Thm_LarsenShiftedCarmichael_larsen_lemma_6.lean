/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.larsen_lemma_6`, Prove2Me theorem be4f5b08-e222-5404-8911-0a5ee327f0b5
  https://prove2.me/theorems/be4f5b08-e222-5404-8911-0a5ee327f0b5
Statement by vincentmele, published 2026-12-26 21:56 UTC.
Proof used: accepted submission 664f25d6-52e6-4b64-b6c1-d04e44599a26 by vincentmele,
  submitted 2026-12-29 16:51 UTC, accepted 2026-12-29 16:55 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_larsen_lemma_6.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:56 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_6`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_larsen_lemma_6

namespace LarsenShiftedCarmichael

theorem larsen_lemma_6 :
    ∃ c : ℝ, 0 < c ∧ ∃ s : ℕ → ℕ,
      (∀ A : ℝ, ∀ᶠ x : ℕ in Filter.atTop, Real.log x ^ A < (s x : ℝ)) ∧
      ∀ x : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log x))) (Real.sqrt x) x (s x)
          (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log x)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_6

end LarsenShiftedCarmichael
