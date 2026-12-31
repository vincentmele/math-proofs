/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_offdiag`, Prove2Me theorem ff2aef0b-9cb2-543a-b80d-d75f54ed9627
  https://prove2.me/theorems/ff2aef0b-9cb2-543a-b80d-d75f54ed9627
Statement by vincentmele, published 2026-12-30 04:20 UTC.
Proof used: accepted submission 4a843034-4ae2-41e3-8428-662f89654097 by vincentmele,
  submitted 2026-12-30 05:13 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_offdiag.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_offdiag`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_offdiag

namespace LarsenShiftedCarmichael

theorem p246n_offdiag : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
    ∀ s p p' : ℕ, s.Prime → 3 ≤ s → p.Prime → p'.Prime → p ≠ p' → p ≠ s → p' ≠ s → ∀ Q : ℝ, 16 ≤ Q →
      |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0)| ≤
        Q * Real.exp (A * (s + 1) * Real.log (s + Real.log Q + Real.log (p * p'))) *
          (Real.exp (-c * Real.sqrt (Real.log Q)) + (p * p' : ℝ) * Q ^ (-1 / ((s : ℝ) + 1)) +
            Q ^ (-1 / (2 * ((s : ℝ) + 1)))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_offdiag

end LarsenShiftedCarmichael
