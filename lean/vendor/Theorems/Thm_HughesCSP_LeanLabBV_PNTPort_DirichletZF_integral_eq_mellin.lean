/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.integral_eq_mellin`, Prove2Me theorem 9f540dc2-3ebd-5abe-a785-31fe8255687d
  https://prove2.me/theorems/9f540dc2-3ebd-5abe-a785-31fe8255687d
Statement by vincentmele, published 2026-12-22 13:24 UTC.
Proof used: accepted submission f1b04e9b-3f03-4197-a71b-719d2a665c38 by vincentmele,
  submitted 2026-12-22 13:25 UTC, accepted 2026-12-22 13:26 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_integral_eq_mellin.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_integral_eq_mellin`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_integral_eq_mellin

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Finset Filter Asymptotics MeasureTheory Set

open scoped LSeries.notation

variable {N : ℕ}

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.integral_eq_mellin (χ : DirichletCharacter ℂ N) (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1)) = mellin (g χ) (-s) := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_integral_eq_mellin
