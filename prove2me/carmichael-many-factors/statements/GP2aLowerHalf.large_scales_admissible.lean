import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem large_scales_admissible (C₁ X₀ : ℝ) (hC₁ : 1 ≤ C₁) (B τ ε : ℝ) (hB : 2 < B)
    (hτ : 0 < τ) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hVS : VS B) :
    ∃ Ystar : ℝ, ∀ Y : ℝ, Ystar ≤ Y → Admissible C₁ X₀ B τ ε Y := by
  sorry

end GP2aLowerHalf
