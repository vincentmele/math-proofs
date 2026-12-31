/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_1_9_from_thm_1_8`, Prove2Me theorem e88ae758-0a46-515c-b800-80f8333d5004
  https://prove2.me/theorems/e88ae758-0a46-515c-b800-80f8333d5004
Statement by vincentmele, published 2026-12-29 18:27 UTC.
Proof used: accepted submission 796dc903-98ed-469c-8e11-4bc3cff4b434 by vincentmele,
  submitted 2026-12-29 20:20 UTC, accepted 2026-12-29 20:21 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_1_9_from_thm_1_8.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_1_9_from_thm_1_8`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_1_9_from_thm_1_8

namespace LarsenShiftedCarmichael

theorem cor_1_9_from_thm_1_8
    (h18 : ∀ (m : ℕ), 0 < m → ∀ (r : ℤ), IsCompatible r m → ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ))
    (herdos : ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, Odd Q ∧ Squarefree Q ∧ Nat.Coprime Q (Nat.totient Q) ∧ (Nat.totient Q : ℝ) / Q < ε) :
    (∀ m : ℕ, 0 < m → Nat.Coprime m (2 * Nat.totient m) → ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP 0 m x : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (Nat.totient n : ℝ) / n < ε}.Infinite) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_1_9_from_thm_1_8

end LarsenShiftedCarmichael
