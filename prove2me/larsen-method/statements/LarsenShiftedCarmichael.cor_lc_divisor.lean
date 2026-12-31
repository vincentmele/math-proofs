import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace LarsenShiftedCarmichael

theorem cor_lc_divisor (d : ℕ) (hd : 0 < d) (hsq : Squarefree d)
    (hcop : Nat.Coprime d (2 * lambdaA (-1) d)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP 0 d x : ℝ) := by
  sorry

end LarsenShiftedCarmichael
