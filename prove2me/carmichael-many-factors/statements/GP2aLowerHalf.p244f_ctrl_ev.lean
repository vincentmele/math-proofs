import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244f_ctrl_ev (C₁ X₀ γ Cm B a a' : ℝ) (hγ : 0 < γ) (hCm : 1 ≤ Cm) (hB : 2 < B)
    (ha : B - 1 < a) (haa' : a ≤ a') :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ (P : Finset ℕ) (M R : ℕ),
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) → Y ^ (1 / 2 + 3 * γ) ≤ (P.card : ℝ) →
      1 ≤ M → (∀ p ∈ P, (p - 1) ∣ M) → Real.log (M : ℝ) ≤ Cm * Real.log Y ^ B →
      Real.log Y ^ a ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ a' →
      CtrlHyp C₁ X₀ Y (Y ^ (-γ)) P M R ∧ (ctrlKappa Y (Y ^ (-γ)) P.card : ℝ) ≤ 7 * Real.log Y ∧
        Real.log (ctrlD Y (Y ^ (-γ)) P.card M) ≤ (Cm + 7) * Real.log Y ^ B := by
  sorry

end GP2aLowerHalf
