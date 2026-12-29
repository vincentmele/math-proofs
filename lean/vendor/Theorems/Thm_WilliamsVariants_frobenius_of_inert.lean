/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.frobenius_of_inert`, Prove2Me theorem b8922364-f7b3-5cfe-9c29-3c8939d2819f
  https://prove2.me/theorems/b8922364-f7b3-5cfe-9c29-3c8939d2819f
Statement by vincentmele, published 2026-12-24 16:50 UTC.
Proof used: accepted submission a2954109-4763-4ba1-a3f3-ee90295596bf by vincentmele,
  submitted 2026-12-24 20:10 UTC, accepted 2026-12-24 20:11 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_frobenius_of_inert.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_frobenius_of_inert`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_frobenius_of_inert


namespace WilliamsVariants

open Polynomial in
theorem frobenius_of_inert (n : ℕ) (hn : IsSNumber n) (P Q : ℤ)
    (h : ∀ p ∈ n.primeFactors, jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    quadPoly n P Q ∣ X ^ n - (C (P : ZMod n) - X) ∧
    jacobiSym (P ^ 2 - 4 * Q) n = -1 ∧
    Int.gcd (n : ℤ) (2 * Q * (P ^ 2 - 4 * Q)) = 1 := by
  p2m_close @P2MRelease.sol_WilliamsVariants_frobenius_of_inert

end WilliamsVariants
