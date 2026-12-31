/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.four_nonneg`, Prove2Me theorem 3af77865-4193-5f7b-b2d2-4259e79e4d96
  https://prove2.me/theorems/3af77865-4193-5f7b-b2d2-4259e79e4d96
Statement by vincentmele, published 2026-12-22 13:33 UTC.
Proof used: accepted submission a73d6469-39ac-4927-a58d-fc5088787608 by vincentmele,
  submitted 2026-12-22 13:34 UTC, accepted 2026-12-22 13:35 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_four_nonneg.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_four_nonneg`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_ZeroFreeReal
import Batteries.Tactic.Lemma
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_four_nonneg

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

omit [NeZero N]

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.four_nonneg {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (LSeries ↗ArithmeticFunction.vonMangoldt σ).re +
      (LSeries (↗χ₁ * ↗ArithmeticFunction.vonMangoldt) σ).re +
      (LSeries (↗χ₂ * ↗ArithmeticFunction.vonMangoldt) σ).re +
      (LSeries (↗(χ₁ * χ₂) * ↗ArithmeticFunction.vonMangoldt) σ).re := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_four_nonneg
