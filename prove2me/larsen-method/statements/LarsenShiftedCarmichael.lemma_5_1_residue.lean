import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_5_1_residue (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (P : ℕ)
    (hP : AdmissibleMultiplier a b P) :
    ∃ a₀ : ℤ,
      (a₀ : ZMod (multModulus a P)) ^ 2 =
          (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹ ∧
        a₀ ≡ a + 2 [ZMOD 4] ∧ Int.gcd (a₀ - a) (4 * multModulus a P : ℕ) = 2 ∧
        Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P))) % 4 = 2 := by
  sorry

end LarsenShiftedCarmichael
