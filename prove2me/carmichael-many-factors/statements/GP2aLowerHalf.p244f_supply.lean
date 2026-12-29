import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244f_supply (θ B : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : 1 < B) (hAP : APStarB θ B)
    (c : ℝ) (hc : 0 < c) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ (h : ℕ) (P : Finset ℕ), 1 ≤ h ∧ (h : ℝ) ≤ Y ∧
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B)) ∧
      Y ^ (θ * (1 - 1 / B) - c) ≤ (P.card : ℝ) := by
  sorry

end GP2aLowerHalf
