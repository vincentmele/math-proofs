import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_l22_logDeriv_zeta1_bound
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem l22_logDeriv_zeta1_bound (hGRH : ABCarmichael.GRHStatement) (σ t : ℝ) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ‖logDeriv riemannZeta₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (9 * (4 + |t|) ^ 2) / (σ - 1 / 2) ^ 2 := by
  p2m_close @P2MRelease.sol_CarmichaelShort_l22_logDeriv_zeta1_bound

end CarmichaelShort
