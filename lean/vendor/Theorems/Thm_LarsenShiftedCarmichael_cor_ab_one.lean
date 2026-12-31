/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_ab_one`, Prove2Me theorem 74df3359-5db8-5cd3-b55f-082031056272
  https://prove2.me/theorems/74df3359-5db8-5cd3-b55f-082031056272
Statement by vincentmele, published 2026-12-31 02:16 UTC.
Proof used: accepted submission 7fe0cdf2-f2e1-4290-ab49-6158cde53e13 by vincentmele,
  submitted 2026-12-31 02:43 UTC, accepted 2026-12-31 02:46 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_ab_one.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_one`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_ab_one

namespace LarsenShiftedCarmichael

theorem cor_ab_one (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ),
      (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael a b n₁ ∧ Int.gcd n₁ b = 1 ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ)) ∧
    (∀ (d n₁ : ℕ), 0 < d → ABCarmichael.IsABCarmichael a b n₁ → Int.gcd n₁ b = 1 → d ∣ n₁ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b 0 d x : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_one

end LarsenShiftedCarmichael
