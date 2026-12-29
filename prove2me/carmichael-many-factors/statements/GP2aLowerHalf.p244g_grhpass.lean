import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244g_grhpass (hGRH : ABCarmichael.GRHStatement) (θ b₁ b₂ ε : ℝ) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1 / 2) (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ y : ℝ, 1 ≤ y →
      b₁ ≤ Real.log y / Real.log (Real.log (Y ^ θ)) → Real.log y / Real.log (Real.log (Y ^ θ)) ≤ b₂ →
      ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y ^ (1 - θ * (1 - ε)) ∧ ∃ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ 0.55 * Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo y) ∧
        Y ^ (θ * (1 - 1 / (Real.log y / Real.log (Real.log (Y ^ θ))) - 3 * ε)) ≤ P.card := by
  sorry

end GP2aLowerHalf
