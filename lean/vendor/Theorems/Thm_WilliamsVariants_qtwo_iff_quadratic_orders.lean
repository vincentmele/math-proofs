/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.qtwo_iff_quadratic_orders`, Prove2Me theorem fce6a402-6c8c-56b7-b966-ddff72dbf391
  https://prove2.me/theorems/fce6a402-6c8c-56b7-b966-ddff72dbf391
Statement by vincentmele, published 2026-12-24 16:50 UTC.
Proof used: accepted submission 05a1d211-e978-4bc9-880f-0b25c0259b89 by vincentmele,
  submitted 2026-12-24 20:11 UTC, accepted 2026-12-24 20:12 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_qtwo_iff_quadratic_orders.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_qtwo_iff_quadratic_orders`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_qtwo_iff_quadratic_orders


namespace WilliamsVariants

open Polynomial in
theorem qtwo_iff_quadratic_orders (n : ℕ) (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    IsQTwo n ↔ ∀ P Q : ℤ, IsCoprime (P ^ 2 - 4 * Q) (n : ℤ) →
      ∀ α : AdjoinRoot (quadPoly n P Q), α ^ (n ^ 2) = α := by
  p2m_close @P2MRelease.sol_WilliamsVariants_qtwo_iff_quadratic_orders

end WilliamsVariants
