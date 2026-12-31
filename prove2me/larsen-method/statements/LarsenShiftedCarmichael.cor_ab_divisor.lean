import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem cor_ab_divisor (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (d : ℕ) (hd : 0 < d) :
    (Odd d ∧ Squarefree d ∧ Int.gcd b d = 1 ∧ Nat.Coprime d (lambdaA a d) ∧ Int.gcd b (lambdaA a d) = 1) ↔
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b 0 d x : ℝ) := by
  sorry

end LarsenShiftedCarmichael
