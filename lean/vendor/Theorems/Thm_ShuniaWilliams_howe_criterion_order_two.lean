/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ShuniaWilliams.howe_criterion_order_two`, Prove2Me theorem d5d15a35-9d8e-540e-94aa-586980474f98
  https://prove2.me/theorems/d5d15a35-9d8e-540e-94aa-586980474f98
Statement by vincentmele, published 2026-12-21 18:03 UTC.
Proof used: accepted submission ed597fa5-0926-4410-899b-64522c712565 by vincentmele,
  submitted 2026-12-21 18:52 UTC, accepted 2026-12-21 18:53 UTC;
  its module is `vendor/Proofs/Sol_ShuniaWilliams_howe_criterion_order_two.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 18:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ShuniaWilliams_howe_criterion_order_two`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import P2MRelease.Close
import Proofs.Sol_ShuniaWilliams_howe_criterion_order_two

namespace ShuniaWilliams
theorem howe_criterion_order_two (n : ℕ) (hn : 1 < n) (hnc : ¬ n.Prime) :
    IsCarmichaelOfOrder 2 n ↔
      Squarefree n ∧
        ∀ p ∈ n.primeFactors, ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
          ∃ i : ℕ, n % (p ^ r - 1) = p ^ i % (p ^ r - 1) := by
  p2m_close @P2MRelease.sol_ShuniaWilliams_howe_criterion_order_two
end ShuniaWilliams
