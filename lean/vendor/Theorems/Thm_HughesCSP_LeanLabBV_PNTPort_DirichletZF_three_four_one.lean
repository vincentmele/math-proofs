/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.three_four_one`, Prove2Me theorem 36091949-9b8f-57f6-90a5-013c877178a8
  https://prove2.me/theorems/36091949-9b8f-57f6-90a5-013c877178a8
Statement by vincentmele, published 2026-12-22 13:23 UTC.
Proof used: accepted submission 56a89964-9cd2-48f4-aafe-f707b1f7c566 by vincentmele,
  submitted 2026-12-22 13:24 UTC, accepted 2026-12-22 13:24 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex LSeries ArithmeticFunction DirichletCharacter

open scoped LSeries.notation

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.three_four_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ
          / LFunction (1 : DirichletCharacter ℂ N) σ).re
      + 4 * (-deriv (LFunction χ) (σ + t * I) / LFunction χ (σ + t * I)).re
      + (-deriv (LFunction (χ ^ 2)) (σ + 2 * t * I) / LFunction (χ ^ 2) (σ + 2 * t * I)).re := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_three_four_one
