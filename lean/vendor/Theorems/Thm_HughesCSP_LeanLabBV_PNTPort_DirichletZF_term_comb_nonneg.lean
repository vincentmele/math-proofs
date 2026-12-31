/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.term_comb_nonneg`, Prove2Me theorem 6d783c38-aeb9-5ae6-bc4c-a15fccf798a1
  https://prove2.me/theorems/6d783c38-aeb9-5ae6-bc4c-a15fccf798a1
Statement by vincentmele, published 2026-12-22 13:23 UTC.
Proof used: accepted submission 4305565c-b06c-44ba-a414-47d22cfcbcce by vincentmele,
  submitted 2026-12-22 13:24 UTC, accepted 2026-12-22 13:24 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_comb_nonneg.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_comb_nonneg`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_comb_nonneg

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex LSeries ArithmeticFunction DirichletCharacter

open scoped LSeries.notation

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.term_comb_nonneg {N : ℕ} (χ : DirichletCharacter ℂ N) (σ : ℝ) (t : ℝ)
    (n : ℕ) :
    0 ≤ 3 * (term (↗(1 : DirichletCharacter ℂ N) * ↗Λ) σ n).re
      + 4 * (term (↗χ * ↗Λ) (σ + t * I) n).re
      + (term (↗(χ ^ 2) * ↗Λ) (σ + 2 * t * I) n).re := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_comb_nonneg
