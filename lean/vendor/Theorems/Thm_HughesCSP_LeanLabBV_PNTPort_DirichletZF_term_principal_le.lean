/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.term_principal_le`, Prove2Me theorem e2896d4c-ad41-5d14-bcfb-813cb3a871f5
  https://prove2.me/theorems/e2896d4c-ad41-5d14-bcfb-813cb3a871f5
Statement by vincentmele, published 2026-12-22 13:31 UTC.
Proof used: accepted submission 659f45af-e79e-4b19-846b-10e7d8932d47 by vincentmele,
  submitted 2026-12-22 13:33 UTC, accepted 2026-12-22 13:33 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_principal_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_principal_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Batteries.Tactic.Lemma
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_principal_le

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter

open scoped LSeries.notation

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.term_principal_le {N : ℕ} (σ : ℝ) (n : ℕ) :
    (LSeries.term (↗(1 : DirichletCharacter ℂ N) * ↗ArithmeticFunction.vonMangoldt) σ n).re ≤
      (LSeries.term ↗ArithmeticFunction.vonMangoldt σ n).re := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_term_principal_le
