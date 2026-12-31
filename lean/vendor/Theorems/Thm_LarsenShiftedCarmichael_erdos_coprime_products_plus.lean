/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.erdos_coprime_products_plus`, Prove2Me theorem 36787dc1-f0f3-5cb1-80d6-c69d231015c6
  https://prove2.me/theorems/36787dc1-f0f3-5cb1-80d6-c69d231015c6
Statement by vincentmele, published 2026-12-30 22:22 UTC.
Proof used: accepted submission b3089dc5-7459-4bdc-82a0-251b00c795a2 by vincentmele,
  submitted 2026-12-30 22:39 UTC, accepted 2026-12-30 22:41 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_erdos_coprime_products_plus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 22:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_erdos_coprime_products_plus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_erdos_coprime_products_plus

namespace LarsenShiftedCarmichael

theorem erdos_coprime_products_plus (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, Odd Q ∧ Squarefree Q ∧ Nat.Coprime Q (∏ p ∈ Q.primeFactors, (p + 1)) ∧
      (Nat.totient Q : ℝ) / Q < ε := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_erdos_coprime_products_plus

end LarsenShiftedCarmichael
