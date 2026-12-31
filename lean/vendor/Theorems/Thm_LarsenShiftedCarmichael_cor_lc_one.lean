/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_lc_one`, Prove2Me theorem 78205dd0-8808-5555-afbc-ea83ff35d19d
  https://prove2.me/theorems/78205dd0-8808-5555-afbc-ea83ff35d19d
Statement by vincentmele, published 2026-12-30 18:59 UTC.
Proof used: accepted submission 9ecda205-a354-47fc-9910-3eb33e825d99 by vincentmele,
  submitted 2026-12-30 19:40 UTC, accepted 2026-12-30 19:42 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_lc_one.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_one`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_lc_one

namespace LarsenShiftedCarmichael

theorem cor_lc_one :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ),
      (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael (-1) (-1) n₁ ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP r m x : ℝ)) ∧
    (∀ (d n₁ : ℕ), 0 < d → ABCarmichael.IsABCarmichael (-1) (-1) n₁ → d ∣ n₁ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP 0 d x : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_one

end LarsenShiftedCarmichael
