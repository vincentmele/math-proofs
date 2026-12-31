/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_lc_one_from_seeds`, Prove2Me theorem adb99a18-473f-5dfb-8d41-45fd2313fa52
  https://prove2.me/theorems/adb99a18-473f-5dfb-8d41-45fd2313fa52
Statement by vincentmele, published 2026-12-30 18:58 UTC.
Proof used: accepted submission 1890903d-32ae-4eb0-b897-be8055203b6d by vincentmele,
  submitted 2026-12-30 19:37 UTC, accepted 2026-12-30 19:40 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_lc_one_from_seeds.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_one_from_seeds`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_lc_one_from_seeds

namespace LarsenShiftedCarmichael

theorem cor_lc_one_from_seeds (hS : SeedProperty (1 / 108)) :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ),
      (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael (-1) (-1) n₁ ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP r m x : ℝ)) ∧
    (∀ (d n₁ : ℕ), 0 < d → ABCarmichael.IsABCarmichael (-1) (-1) n₁ → d ∣ n₁ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP 0 d x : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_one_from_seeds

end LarsenShiftedCarmichael
