/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Davenport.estermann_lemma`, Prove2Me theorem bbb62472-59c4-4f1e-97ca-7950d67a56d7
  https://prove2.me/theorems/bbb62472-59c4-4f1e-97ca-7950d67a56d7
Statement by dbenbenn, published 2026-10-08 19:22 UTC.
Proof used: accepted submission ffa53d20-8eb5-4d9a-9a39-4c331ec4d55c by dbenbenn,
  submitted 2026-10-08 20:33 UTC, accepted 2026-10-08 20:38 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Davenport_estermann_lemma.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Davenport_estermann_lemma`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
