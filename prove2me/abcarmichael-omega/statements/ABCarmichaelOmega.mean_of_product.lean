import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem mean_of_product (N : ℕ) (hN : 1 ≤ N) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (∫ θ in (0 : ℝ)..1, ∏ i, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * phase θ‖) ≤
        (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N) ∧
      (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N) ≤
        Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * N)) := by
  sorry

end ABCarmichaelOmega
