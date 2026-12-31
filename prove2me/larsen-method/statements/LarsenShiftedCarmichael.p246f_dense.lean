import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_dense (θ θ' ι : ℝ) (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1) (hι : 0 < ι) (hι1 : ι ≤ 1 / 1000)
    (H : ℕ) (hH : 1 ≤ H) (y₁ : ℝ) (hy₁ : 2 ≤ y₁) (Jf Pf : ℝ → ℕ) (Nf : ℝ → ℝ)
    (hb : ∀ y, y₁ ≤ y → y ≤ (Jf y : ℝ) ∧ 2 ≤ Pf y ∧ Real.log (Pf y) ≤ 7 * y ^ θ' * Real.log y ∧
      Real.log (Jf y) ≤ 400 * y ^ θ * Real.log y ∧ y ^ θ' * Real.log y / 100 ≤ Real.log (Nf y) ∧
      Real.log (Nf y) ≤ y) :
    ∀ η : ℝ, 0 < η → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∃ y : ℝ, y₁ ≤ y ∧ ∃ J' : ℕ, Jf y ^ 2 ≤ J' ∧
      (J' : ℝ) ≤ Nf y ^ ι ∧ 1 < (Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ)) ∧ (Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ)) ≤ X ∧
      Real.log X ≤ (1 + η) * Real.log ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) := by
  sorry

end LarsenShiftedCarmichael
