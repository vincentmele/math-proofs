/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.box_zero_bound`, Prove2Me theorem eace115f-fddb-50dd-acf6-496536440e12
  https://prove2.me/theorems/eace115f-fddb-50dd-acf6-496536440e12
Statement by vincentmele, published 2026-12-22 13:33 UTC.
Proof used: accepted submission 09f216e3-4036-4e9e-a3c5-3fb5d8ec030a by vincentmele,
  submitted 2026-12-22 13:35 UTC, accepted 2026-12-22 13:36 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_box_zero_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_box_zero_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_ZeroFreeReal
import Batteries.Tactic.Lemma
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_box_zero_bound

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.box_zero_bound {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / 31) {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) (hb : 1 - η ≤ ρ.re)
    (hg : |ρ.im| ≤ η) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + 2 * η) /
        DirichletCharacter.LFunction χ (1 + 2 * η)).re ≤
      K0 * Real.log (Bt N 0) - 4 / (15 * η) := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_box_zero_bound
