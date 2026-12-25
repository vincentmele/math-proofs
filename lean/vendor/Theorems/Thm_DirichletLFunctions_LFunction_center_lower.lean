import Mathlib
import P2MRelease.Close
import Proofs.Sol_DirichletLFunctions_LFunction_center_lower

namespace DirichletLFunctions

open DirichletCharacter in
theorem LFunction_center_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 2 ≤ s.re) : (1 : ℝ) / 4 ≤ ‖LFunction χ s‖ := by p2m_close @P2MRelease.sol_DirichletLFunctions_LFunction_center_lower

end DirichletLFunctions
