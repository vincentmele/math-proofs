import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_borel_caratheodory_deriv
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem borel_caratheodory_deriv {F : ℂ → ℂ} {z₀ : ℂ} {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hF : DifferentiableOn ℂ F (Metric.ball z₀ R)) (h0 : F z₀ = 0)
    (hre : ∀ z ∈ Metric.ball z₀ R, (F z).re ≤ A) :
    ∀ z ∈ Metric.ball z₀ R, ‖deriv F z‖ ≤ 8 * A * R / (R - ‖z - z₀‖) ^ 2 := by
  p2m_close @P2MRelease.sol_CarmichaelShort_borel_caratheodory_deriv

end CarmichaelShort
