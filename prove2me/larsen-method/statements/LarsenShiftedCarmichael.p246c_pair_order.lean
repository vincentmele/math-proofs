import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246c_pair_order (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (T n₂ n₃ : ℕ)
    (hn₂ : 2 ^ 100 < n₂) (hbn : (b.natAbs : ℝ) < (n₂ : ℝ) ^ ((1 : ℝ) / 100))
    (hn₃ : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100)) (p₂ p₃ : ℕ)
    (hp₂ : p₂ ∈ P2set a T n₂) (hp₃ : p₃ ∈ P3set a b T n₂ n₃)
    (hord : Odd (orderOf (((a * b : ℤ) : ZMod (halfShift a p₃))⁻¹ * (p₂ : ZMod (halfShift a p₃))))) :
    Odd (orderOf ((b : ZMod (multModulus a (p₂ * p₃))) *
      ((p₂ * p₃ : ℕ) : ZMod (multModulus a (p₂ * p₃)))⁻¹)) := by
  sorry

end LarsenShiftedCarmichael
