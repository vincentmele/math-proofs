/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.im_eq_zero_of_sq`, Prove2Me theorem 22dc1fbf-9990-5024-a1a6-bd9dbeeccdfd
  https://prove2.me/theorems/22dc1fbf-9990-5024-a1a6-bd9dbeeccdfd
Statement by vincentmele, published 2026-12-22 13:33 UTC.
Proof used: accepted submission 29daa3e9-07ad-4e4a-a1cf-b49624a51c52 by vincentmele,
  submitted 2026-12-22 13:34 UTC, accepted 2026-12-22 13:34 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_im_eq_zero_of_sq.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_im_eq_zero_of_sq`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_ZeroFreeReal
import Batteries.Tactic.Lemma
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_im_eq_zero_of_sq

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.im_eq_zero_of_sq {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (n : ℕ) :
    (χ n).im = 0 := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_im_eq_zero_of_sq
