/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246p_lower`, Prove2Me theorem 86bbce40-ee72-5b33-8ac1-bc8caf673baf
  https://prove2.me/theorems/86bbce40-ee72-5b33-8ac1-bc8caf673baf
Statement by vincentmele, published 2026-12-29 18:22 UTC.
Proof used: accepted submission fbb679ba-c73c-4585-b684-bfb322bf151f by vincentmele,
  submitted 2026-12-29 18:30 UTC, accepted 2026-12-29 18:34 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246p_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246p_lower

namespace LarsenShiftedCarmichael

theorem p246p_lower :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ a : ℤ, (a = 1 ∨ a = -1) → ∀ (N : ℕ) (c : ℤ), 0 < N → Int.gcd c N = 1 →
      Int.gcd (c - a) N = 1 →
      ∀ᶠ n : ℕ in Filter.atTop,
        c₁ * (n / (Nat.totient N * Real.log n ^ 2)) ≤
          ({p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧
            (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
            (p : ℤ) ≡ c [ZMOD N]}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_lower

end LarsenShiftedCarmichael
