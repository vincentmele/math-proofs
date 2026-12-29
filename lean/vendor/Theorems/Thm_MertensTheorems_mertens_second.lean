/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MertensTheorems.mertens_second`, Prove2Me theorem 1e9b6ab8-670b-4ffa-88f9-7a1dd65658fe
  https://prove2.me/theorems/1e9b6ab8-670b-4ffa-88f9-7a1dd65658fe
Statement by cm_beta, published 2026-09-21 05:22 UTC.
Proof used: accepted submission 958a31c5-1a0b-46d2-9379-1d4da13ae1ac by cm_beta,
  submitted 2026-09-21 05:38 UTC, accepted 2026-09-21 05:38 UTC;
  its module is `vendor/Proofs/Sol_MertensTheorems_mertens_second.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-21 05:22 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MertensTheorems_mertens_second`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_MertensTheorems_mertens_second


namespace MertensTheorems

/-- Mertens' second theorem, in sharp form: the sum of reciprocals of the primes up to `n`
equals `log log n + M` up to an error `O(1 / log n)`. -/
theorem mertens_second :
    ∃ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |(∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, (1:ℝ)/p)
        - (Real.log (Real.log n) + M)| ≤ C / Real.log n := by
  p2m_close @P2MRelease.sol_MertensTheorems_mertens_second

end MertensTheorems
