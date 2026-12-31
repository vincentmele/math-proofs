/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.three_four_one_LSeries`, Prove2Me theorem 848be912-2e2f-5fe2-b719-47a5f1924435
  https://prove2.me/theorems/848be912-2e2f-5fe2-b719-47a5f1924435
Statement by vincentmele, published 2026-12-22 13:23 UTC.
Proof used: accepted submission 62eca5b0-995d-4fd6-b71e-af884b11fd11 by vincentmele,
  submitted 2026-12-22 13:24 UTC, accepted 2026-12-22 13:24 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one_LSeries.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one_LSeries`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one_LSeries

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex LSeries ArithmeticFunction DirichletCharacter

open scoped LSeries.notation

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.three_four_one_LSeries {N : ℕ} (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    0 ≤ 3 * (L (↗(1 : DirichletCharacter ℂ N) * ↗Λ) σ).re
      + 4 * (L (↗χ * ↗Λ) (σ + t * I)).re
      + (L (↗(χ ^ 2) * ↗Λ) (σ + 2 * t * I)).re := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one_LSeries
