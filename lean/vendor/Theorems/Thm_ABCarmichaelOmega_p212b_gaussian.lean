import Mathlib
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212b_gaussian

namespace ABCarmichaelOmega

theorem p212b_gaussian (N : ℕ) (hN : 1 ≤ N) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N) ≤
      Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * N)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212b_gaussian

end ABCarmichaelOmega
