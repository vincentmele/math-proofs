import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem cor_ab_one (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ),
      (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael a b n₁ ∧ Int.gcd n₁ b = 1 ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ)) ∧
    (∀ (d n₁ : ℕ), 0 < d → ABCarmichael.IsABCarmichael a b n₁ → Int.gcd n₁ b = 1 → d ∣ n₁ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b 0 d x : ℝ)) := by
  sorry

end LarsenShiftedCarmichael
