import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem powersmooth_count (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → M ≤ y → M ≤ Real.log x / Real.log y → Real.log x ^ (1 + ε) ≤ y →
      x * Real.exp (-((1 + δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) ≤
          (PsiStar x y : ℝ) ∧
        PsiStar x y ≤ PsiSmooth x y ∧
        (PsiSmooth x y : ℝ) ≤
          x * Real.exp (-((1 - δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) := by
  sorry

end GP2aLowerHalf
