/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.principal_bound`, Prove2Me theorem fd3349fc-7bcd-5285-a622-87d2d2f9f024
  https://prove2.me/theorems/fd3349fc-7bcd-5285-a622-87d2d2f9f024
Statement by vincentmele, published 2026-12-22 13:31 UTC.
Proof used: accepted submission d4be8747-2d19-496c-84ee-1861b21b2bb0 by vincentmele,
  submitted 2026-12-22 13:33 UTC, accepted 2026-12-22 13:33 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_principal_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_principal_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Batteries.Tactic.Lemma
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_principal_bound

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter

open scoped LSeries.notation

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.principal_bound : ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) [NeZero N] (d : ℝ), d ∈ Ioo 0 1 →
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (1 + d) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (1 + d)).re ≤ 1 / d + A := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_principal_bound
