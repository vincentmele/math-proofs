/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_1_9`, Prove2Me theorem 0cb57657-4460-580f-b42b-2bae4e095496
  https://prove2.me/theorems/0cb57657-4460-580f-b42b-2bae4e095496
Statement by vincentmele, published 2026-12-29 18:27 UTC.
Proof used: accepted submission d21885d4-843d-463e-9c63-4dd1ece067b7 by vincentmele,
  submitted 2026-12-30 05:46 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_1_9.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_1_9`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_1_9

namespace LarsenShiftedCarmichael

theorem cor_1_9 :
    (∀ m : ℕ, 0 < m → Nat.Coprime m (2 * Nat.totient m) → ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP 0 m x : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (Nat.totient n : ℝ) / n < ε}.Infinite) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_1_9

end LarsenShiftedCarmichael
