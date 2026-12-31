import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246z_quad_char (m : ℕ) (hm : Odd m) (χ : (ZMod m)ˣ →* ℤˣ) :
    ∃ q : ℕ, q ∣ m ∧ Squarefree q ∧ (χ ≠ 1 → 1 < q) ∧
      ∀ u : (ZMod m)ˣ, (χ u : ℤ) = jacobiSym ((u : ZMod m).val : ℤ) q := by
  sorry

end LarsenShiftedCarmichael
