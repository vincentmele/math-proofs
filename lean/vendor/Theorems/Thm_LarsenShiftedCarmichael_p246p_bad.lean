/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246p_bad`, Prove2Me theorem 23961317-99d5-50e0-b1f5-867b70879aa1
  https://prove2.me/theorems/23961317-99d5-50e0-b1f5-867b70879aa1
Statement by vincentmele, published 2026-12-29 18:22 UTC.
Proof used: accepted submission af8f612b-0a68-40b7-92f8-5c0efa15444a by vincentmele,
  submitted 2026-12-29 18:33 UTC, accepted 2026-12-29 18:38 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246p_bad.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_bad`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246p_bad

namespace LarsenShiftedCarmichael

theorem p246p_bad :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ Y₀ : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ a : ℤ, (a = 1 ∨ a = -1) →
      ∀ (N : ℕ) (c : ℤ) (y : ℝ), 0 < N → Y₀ ≤ y → Int.gcd c N = 1 → Int.gcd (c - a) N = 1 →
      (∀ q ∈ N.primeFactors, y ^ ((1 : ℝ) / 100) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y) →
      ∀ᶠ n : ℕ in Filter.atTop,
        ({p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ ¬ InTT T (halfShift a p) ∧
            (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
            (p : ℤ) ≡ c [ZMOD N]}.ncard : ℝ) ≤
          C₂ / 2 ^ T * (n / (N * Real.log n ^ 2)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_bad

end LarsenShiftedCarmichael
