/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.williams_basic`, Prove2Me theorem 2fc4f65b-54c7-5f0f-b589-1d7fe5b57fc5
  https://prove2.me/theorems/2fc4f65b-54c7-5f0f-b589-1d7fe5b57fc5
Statement by vincentmele, published 2026-12-24 16:48 UTC.
Proof used: accepted submission cb5ab91d-ea14-431c-be1e-7247b070365c by vincentmele,
  submitted 2026-12-24 18:49 UTC, accepted 2026-12-24 18:51 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_williams_basic.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:48 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_williams_basic`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_williams_basic


namespace WilliamsVariants

theorem williams_basic (n : ℕ) :
    (Squarefree n → 1 < n → ¬ n.Prime →
      (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1)) →
      ShuniaWilliams.IsWilliamsNumber n) ∧
    (ShuniaWilliams.IsWilliamsNumber n →
      ¬ 3 ∣ n ∧ ∀ p ∈ n.primeFactors, 5 ≤ p ∧ p % 12 = n % 12) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_williams_basic

end WilliamsVariants
