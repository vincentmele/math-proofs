import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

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
  sorry

end LarsenShiftedCarmichael
