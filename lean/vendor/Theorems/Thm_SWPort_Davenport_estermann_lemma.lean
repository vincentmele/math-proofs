import Mathlib
import Batteries.Tactic.Lemma
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_estermann_lemma

section

namespace SWPort

open Finset DirichletCharacter

open Topology
open scoped ComplexOrder

theorem _root_.SWPort.Davenport.estermann_lemma (f : ℂ → ℂ) (M : ℝ) (r : ℕ → ℝ) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.closedBall (2 : ℂ) (3 / 2)))
    (hfM : ∀ s ∈ Metric.closedBall (2 : ℂ) (3 / 2), ‖f s‖ ≤ M)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (r n : ℂ)) s)
    (hF : ∀ s : ℂ, 1 < s.re → riemannZeta s * f s = LSeries (fun n => (r n : ℂ)) s)
    (hr₁ : r 1 = 1) (hr : ∀ n, 0 ≤ r n)
    (σ : ℝ) (hσ : 19 / 20 ≤ σ) (hσ₁ : σ < 1) (hfσ : 0 ≤ (f σ).re) :
    (1 / 4) * (1 - σ) * M ^ (-(3 * (1 - σ))) ≤ (f 1).re := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_estermann_lemma

end SWPort
end
