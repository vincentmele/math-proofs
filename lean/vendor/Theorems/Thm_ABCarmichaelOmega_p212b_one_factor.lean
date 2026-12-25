import Mathlib
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212b_one_factor

namespace ABCarmichaelOmega

theorem p212b_one_factor (N : ℕ) (ρ : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z * phase θ‖ ^ N) ≤
      ∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212b_one_factor

end ABCarmichaelOmega
