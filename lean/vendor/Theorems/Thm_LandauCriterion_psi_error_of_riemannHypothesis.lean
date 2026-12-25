import Mathlib
import P2MRelease.Close
import Proofs.Sol_LandauCriterion_psi_error_of_riemannHypothesis

namespace LandauCriterion
theorem psi_error_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by p2m_close @P2MRelease.sol_LandauCriterion_psi_error_of_riemannHypothesis
end LandauCriterion
