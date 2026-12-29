/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Erdos1210.mertens_reciprocal_prime_upper`, Prove2Me theorem 0c9fc18f-bfc8-4a62-8984-30f9328300aa
  https://prove2.me/theorems/0c9fc18f-bfc8-4a62-8984-30f9328300aa
Statement by junyihjy, published 2026-09-30 16:34 UTC.
Proof used: accepted submission b0a8024b-fedd-4d02-b52a-820cf7cc6a20 by savarin,
  submitted 2026-10-06 20:56 UTC, accepted 2026-10-06 20:57 UTC;
  its module is `vendor/Proofs/Sol_Erdos1210_mertens_reciprocal_prime_upper.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-09-30 16:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Erdos1210_mertens_reciprocal_prime_upper`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_Erdos1210_mertens_reciprocal_prime_upper

namespace Erdos1210

theorem mertens_reciprocal_prime_upper :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      Finset.sum (Finset.filter Nat.Prime (Finset.range n)) (fun p => 1 / (p : ℝ)) ≤
        Real.log (Real.log (n : ℝ)) + C := by p2m_close @P2MRelease.sol_Erdos1210_mertens_reciprocal_prime_upper

end Erdos1210
