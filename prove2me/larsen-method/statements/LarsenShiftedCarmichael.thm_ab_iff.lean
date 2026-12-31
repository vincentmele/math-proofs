import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem thm_ab_iff (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ) :
    ((∃ n : ℕ, ABCarmichael.IsABCarmichael a b n ∧ Int.gcd n b = 1 ∧ (n : ℤ) ≡ r [ZMOD m]) ↔
      IsABCompatible a b r m) ∧
    (IsABCompatible a b r m ↔
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ)) := by
  sorry

end LarsenShiftedCarmichael
