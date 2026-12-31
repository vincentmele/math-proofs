import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_kernel (N : ℕ) (hN : 0 < N) (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hodd : Odd (orderOf χ)) :
    ∃ H : Subgroup (ZMod N)ˣ, H ≠ ⊤ ∧ Odd H.index ∧
      ∀ z : ZMod N, χ z = 1 ↔ ∃ u ∈ H, (u : ZMod N) = z := by
  sorry

end LarsenShiftedCarmichael
