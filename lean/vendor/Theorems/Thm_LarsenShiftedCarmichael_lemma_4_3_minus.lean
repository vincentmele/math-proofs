/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_4_3_minus`, Prove2Me theorem 5fc463cf-cd67-5744-9cd7-c458afec6993
  https://prove2.me/theorems/5fc463cf-cd67-5744-9cd7-c458afec6993
Statement by vincentmele, published 2026-12-29 18:20 UTC.
Proof used: accepted submission e6a3e8e3-0af8-4062-a9d1-50ee7d6cf29c by vincentmele,
  submitted 2026-12-29 20:56 UTC, accepted 2026-12-29 20:59 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_4_3_minus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_3_minus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_4_3_minus

namespace LarsenShiftedCarmichael

theorem lemma_4_3_minus (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, ∀ (d : ℕ) (x : ℝ), 2 ≤ x →
      ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k - 1).Prime ∧ x ^ ι ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
        C * (∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * x /
          Real.log x ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_3_minus

end LarsenShiftedCarmichael
