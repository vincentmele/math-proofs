/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246p_heart`, Prove2Me theorem 9480a400-ad98-58c6-8c4a-cadb20d1e256
  https://prove2.me/theorems/9480a400-ad98-58c6-8c4a-cadb20d1e256
Statement by vincentmele, published 2026-12-29 18:21 UTC.
Proof used: accepted submission 08424107-26ce-4ad4-88d8-d7c6e1a23584 by vincentmele,
  submitted 2026-12-29 18:38 UTC, accepted 2026-12-29 18:39 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246p_heart.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_heart`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246p_heart

namespace LarsenShiftedCarmichael

theorem p246p_heart :
    ∃ (T₀ : ℕ) (Y₀ : ℝ), ∀ T : ℕ, T₀ ≤ T → ∀ a : ℤ, (a = 1 ∨ a = -1) →
      ∀ (N : ℕ) (c : ℤ) (y : ℝ), 0 < N → Y₀ ≤ y → Int.gcd c N = 1 → Int.gcd (c - a) N = 1 →
      (∀ q ∈ N.primeFactors, y ^ ((1 : ℝ) / 100) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ (1 - ε) ≤
          ({p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ InTT T (halfShift a p) ∧
              (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
              (p : ℤ) ≡ c [ZMOD N]}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_heart

end LarsenShiftedCarmichael
