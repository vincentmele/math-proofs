/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.larsen_lemma_3`, Prove2Me theorem 6e6f1f77-7c89-5d26-af47-5decdc6fd1f5
  https://prove2.me/theorems/6e6f1f77-7c89-5d26-af47-5decdc6fd1f5
Statement by vincentmele, published 2026-12-26 21:50 UTC.
Proof used: accepted submission 87824277-c9fd-4ad6-aaf8-3d1da6d3dcb0 by vincentmele,
  submitted 2026-12-29 16:47 UTC, accepted 2026-12-29 16:52 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_larsen_lemma_3.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_3`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_larsen_lemma_3

namespace LarsenShiftedCarmichael

theorem larsen_lemma_3 (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, ∀ (d : ℕ) (x : ℝ), 2 ≤ x →
      ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k + 1).Prime ∧ x ^ ι ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
        C * (∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * x /
          Real.log x ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_3

end LarsenShiftedCarmichael
