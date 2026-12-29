import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244e_psmooth_upper (b₁ b₂ δ : ℝ) (hb₁ : 1 < b₁) (hb₂ : b₁ ≤ b₂) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → Real.log x ^ b₁ ≤ y → y ≤ Real.log x ^ b₂ →
      (PsiSmooth x y : ℝ) ≤ x * Real.exp (-((1 - δ) * (Real.log x / Real.log y) *
        Real.log (Real.log x / Real.log y))) := by
  sorry

end GP2aLowerHalf
