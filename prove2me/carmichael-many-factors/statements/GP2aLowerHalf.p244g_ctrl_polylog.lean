import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244g_ctrl_polylog (C₁ X₀ γ C B ρ : ℝ) (hC₁ : 1 ≤ C₁) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1 / 4)
    (hC : 0 ≤ C) (hB : 1 < B) (hρ : 1 < ρ) (hρB : B < ρ + 1) :
    ∃ ℓ₀ : ℝ, ∀ Y : ℝ, 0 < Y → ℓ₀ ≤ Real.log Y → ∀ (P : Finset ℕ) (M R : ℕ),
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) → Y ^ (1 / 2 + 3 * γ) ≤ P.card →
      1 ≤ M → (∀ p ∈ P, (p - 1) ∣ M) → Real.log M ≤ C * Real.log Y ^ B →
      Real.log Y ^ ρ ≤ R → (R : ℝ) ≤ Real.log Y ^ ρ + 1 →
      CtrlHyp C₁ X₀ Y (Y ^ (-γ)) P M R ∧ (ctrlKappa Y (Y ^ (-γ)) P.card : ℝ) ≤ 7 * Real.log Y ∧
        Real.log (ctrlD Y (Y ^ (-γ)) P.card M) ≤ C * Real.log Y ^ B + 7 * Real.log Y ^ 2 := by
  sorry

end GP2aLowerHalf
