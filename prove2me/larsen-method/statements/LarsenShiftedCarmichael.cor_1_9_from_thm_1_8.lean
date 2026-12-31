import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem cor_1_9_from_thm_1_8
    (h18 : ∀ (m : ℕ), 0 < m → ∀ (r : ℤ), IsCompatible r m → ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ))
    (herdos : ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, Odd Q ∧ Squarefree Q ∧ Nat.Coprime Q (Nat.totient Q) ∧ (Nat.totient Q : ℝ) / Q < ε) :
    (∀ m : ℕ, 0 < m → Nat.Coprime m (2 * Nat.totient m) → ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP 0 m x : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (Nat.totient n : ℝ) / n < ε}.Infinite) := by
  sorry

end LarsenShiftedCarmichael
