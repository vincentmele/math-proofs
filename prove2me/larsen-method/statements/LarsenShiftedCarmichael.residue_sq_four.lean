import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem residue_sq_four (a b : ℤ) (P : ℕ) (hM : 0 < multModulus a P) (a₀ : ℤ)
    (ha₀ : (a₀ : ZMod (multModulus a P)) ^ 2 =
      (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹)
    (hodd : ¬ Odd (orderOf ((b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹))) :
    4 ∣ Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P))) := by
  sorry

end LarsenShiftedCarmichael
