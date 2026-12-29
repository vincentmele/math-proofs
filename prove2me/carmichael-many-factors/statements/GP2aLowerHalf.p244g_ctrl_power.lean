import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244g_ctrl_power (C₁ X₀ σ : ℝ) (hC₁ : 1 ≤ C₁) (hσ₀ : 0 ≤ σ) (hσ : σ < 2 / 5) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ (P : Finset ℕ) (M R : ℕ),
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) → Y ^ (24 / 25 : ℝ) ≤ P.card →
      1 ≤ M → (∀ p ∈ P, (p - 1) ∣ M) → Real.log M ≤ Y ^ σ →
      Y ^ (2 / 5 : ℝ) ≤ R → (R : ℝ) ≤ Y ^ (2 / 5 : ℝ) + 1 →
      CtrlHyp C₁ X₀ Y (Y ^ (-(1 / 100 : ℝ))) P M R ∧
        (ctrlKappa Y (Y ^ (-(1 / 100 : ℝ))) P.card : ℝ) ≤ 7 * Real.log Y ∧
        Real.log (ctrlD Y (Y ^ (-(1 / 100 : ℝ))) P.card M) ≤ Y ^ σ + 7 * Real.log Y ^ 2 := by
  sorry

end GP2aLowerHalf
