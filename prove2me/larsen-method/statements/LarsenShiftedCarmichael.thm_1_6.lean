import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem thm_1_6 (m : ℕ) (hm : 1 ≤ m) (r : ℤ) (hr : Int.gcd r m = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard : ℝ) ∧
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard : ℝ) := by
  sorry

end LarsenShiftedCarmichael
