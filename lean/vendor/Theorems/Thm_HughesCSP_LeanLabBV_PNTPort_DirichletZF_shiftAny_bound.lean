/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.shiftAny_bound`, Prove2Me theorem bf7d7e52-6aad-51fe-a258-31f751a5c332
  https://prove2.me/theorems/bf7d7e52-6aad-51fe-a258-31f751a5c332
Statement by vincentmele, published 2026-12-22 13:31 UTC.
Proof used: accepted submission 6680d5bb-4a10-44b1-b935-dc1e9d35fb45 by vincentmele,
  submitted 2026-12-22 13:33 UTC, accepted 2026-12-22 13:34 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftAny_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftAny_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Batteries.Tactic.Lemma
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftAny_bound

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric

open scoped LSeries.notation ArithmeticFunction.Moebius

variable {N : ℕ} [NeZero N]

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.shiftAny_bound {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {d : ℝ}
    (hd0 : d ∈ Ioo 0 1) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) /
        DirichletCharacter.LFunction χ (1 + d + I * t)).re ≤ K0 * Real.log (Bt N t) := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftAny_bound
