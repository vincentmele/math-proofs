import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246z_two_dual {H : Type} [CommGroup H] [Finite H] (h2 : ∀ h : H, ∃ n : ℕ, h ^ (2 ^ n) = 1)
    (S : Set H) (hS : Subgroup.closure S ≠ ⊤) :
    ∃ ξ : H →* ℤˣ, ξ ≠ 1 ∧ ∀ s ∈ S, ξ s = 1 := by
  sorry

end LarsenShiftedCarmichael
