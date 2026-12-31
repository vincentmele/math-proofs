/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.erdos_coprime_products`, Prove2Me theorem 2d2d9758-1660-5a94-bf90-90c3a6b14c59
  https://prove2.me/theorems/2d2d9758-1660-5a94-bf90-90c3a6b14c59
Statement by vincentmele, published 2026-12-29 18:26 UTC.
Proof used: accepted submission 9f3cc073-17d6-4b26-a68c-82b382d876f2 by vincentmele,
  submitted 2026-12-29 21:54 UTC, accepted 2026-12-29 21:55 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_erdos_coprime_products.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_erdos_coprime_products`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_erdos_coprime_products

namespace LarsenShiftedCarmichael

theorem erdos_coprime_products (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, Odd Q ∧ Squarefree Q ∧ Nat.Coprime Q (Nat.totient Q) ∧ (Nat.totient Q : ℝ) / Q < ε := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_erdos_coprime_products

end LarsenShiftedCarmichael
