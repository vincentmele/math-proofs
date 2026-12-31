import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq

namespace LarsenShiftedCarmichael

theorem residue_sq (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (P : ℕ)
    (hP : SquareMultiplier a b P) :
    ∃ a₀ : ℤ,
      (a₀ : ZMod (multModulus a P)) ^ 2 =
          (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹ ∧
        a₀ ≡ a + 2 [ZMOD 4] ∧ Int.gcd (a₀ - a) (4 * multModulus a P : ℕ) = 2 ∧
        Int.gcd a₀ (4 * multModulus a P : ℕ) = 1 := by
  sorry

end LarsenShiftedCarmichael
