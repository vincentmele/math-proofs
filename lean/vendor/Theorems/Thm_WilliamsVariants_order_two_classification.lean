/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.order_two_classification`, Prove2Me theorem 9d00d467-18c8-5b47-b587-f7a6684420bd
  https://prove2.me/theorems/9d00d467-18c8-5b47-b587-f7a6684420bd
Statement by vincentmele, published 2026-12-24 16:53 UTC.
Proof used: accepted submission 5cd4d65d-6bb7-4c15-9830-61ef172550f6 by vincentmele,
  submitted 2026-12-24 20:12 UTC, accepted 2026-12-24 20:13 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_order_two_classification.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:53 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_order_two_classification`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_order_two_classification


namespace WilliamsVariants

theorem order_two_classification (n : ℕ) (hn : ShuniaWilliams.IsWilliamsNumber n) :
    (ShuniaWilliams.IsCarmichaelOfOrder 2 n ↔ ∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p)) ∧
    (Even n.primeFactors.card → ¬ ShuniaWilliams.IsCarmichaelOfOrder 2 n) ∧
    (n % 8 = 3 ∨ n % 8 = 5 → ShuniaWilliams.IsCarmichaelOfOrder 2 n) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_order_two_classification

end WilliamsVariants
