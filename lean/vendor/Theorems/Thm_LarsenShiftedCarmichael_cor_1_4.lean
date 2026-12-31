/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_1_4`, Prove2Me theorem 987af389-de1e-50d1-a61e-e6b5d55a3908
  https://prove2.me/theorems/987af389-de1e-50d1-a61e-e6b5d55a3908
Statement by vincentmele, published 2026-12-26 21:33 UTC.
Proof used: accepted submission dc91c7eb-05be-4d94-82cf-fd739587a426 by vincentmele,
  submitted 2026-12-28 01:43 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_1_4.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_1_4`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_1_4

namespace LarsenShiftedCarmichael

theorem cor_1_4 :
    (∀ a b : ℤ, (a = 1 ∨ a = -1) → Odd b → ¬ InE b →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x) ∧
    (∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → |b| ≤ 1000 →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.count 1 (-1) x ∧
        x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.count (-1) (-1) x) ∧
    (∀ a b : ℤ, (a = 1 ∨ a = -1) → (|b| ≤ 1000 ∨ ¬ InE b) →
      ({n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs}.Infinite ↔ Odd b)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_1_4

end LarsenShiftedCarmichael
