/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_1_10_from_prop1`, Prove2Me theorem 4813a395-fc7b-5374-809f-87890ac6212a
  https://prove2.me/theorems/4813a395-fc7b-5374-809f-87890ac6212a
Statement by vincentmele, published 2026-12-29 18:28 UTC.
Proof used: accepted submission 2053c7ed-76d5-4b21-9c4a-352f36bf37df by vincentmele,
  submitted 2026-12-29 20:15 UTC, accepted 2026-12-29 20:16 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_1_10_from_prop1.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_1_10_from_prop1`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_1_10_from_prop1

namespace LarsenShiftedCarmichael

theorem cor_1_10_from_prop1 (h15 : Prop1Holds (1 / 108)) :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ), (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael 1 1 n₁ ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ)) ∧
    (∀ (d n₁ : ℕ), 0 < d → ABCarmichael.IsABCarmichael 1 1 n₁ → d ∣ n₁ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP 0 d x : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_1_10_from_prop1

end LarsenShiftedCarmichael
