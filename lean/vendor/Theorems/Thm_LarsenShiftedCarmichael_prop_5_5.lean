/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.prop_5_5`, Prove2Me theorem 5a9fc453-4a55-5271-b6ad-cf48e8a2b89c
  https://prove2.me/theorems/5a9fc453-4a55-5271-b6ad-cf48e8a2b89c
Statement by vincentmele, published 2026-12-27 17:54 UTC.
Proof used: accepted submission b933a9a8-316d-433e-9efa-eec16c0076b8 by vincentmele,
  submitted 2026-12-30 05:55 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_prop_5_5.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 17:54 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_prop_5_5

namespace LarsenShiftedCarmichael

theorem prop_5_5 :
    ∃ T₀ : ℕ,
      (∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → ∀ T : ℕ, T₀ ≤ T → HypothesisLS a b T →
        ∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ p₂ < p₃ ∧ AdmissibleMultiplier a b (p₂ * p₃)) ∧
      ((∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → ∃ T : ℕ, T₀ ≤ T ∧ HypothesisLS a b T) →
        ∀ a b : ℤ, (a = 1 ∨ a = -1) → Odd b → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
          x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5

end LarsenShiftedCarmichael
