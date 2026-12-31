import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246c_modulus (a : ℤ) (ha : a = 1 ∨ a = -1) (p₂ p₃ : ℕ) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (hne : p₂ ≠ p₃)
    (hp₂ : 3 ≤ p₂) (hp₃ : 3 ≤ p₃) :
    multModulus a (p₂ * p₃) = Nat.lcm (halfShift a p₂) (halfShift a p₃) := by
  sorry

end LarsenShiftedCarmichael
