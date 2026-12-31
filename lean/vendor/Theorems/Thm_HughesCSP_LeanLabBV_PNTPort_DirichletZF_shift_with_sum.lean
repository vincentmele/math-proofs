/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.shift_with_sum`, Prove2Me theorem 70d6f185-4c56-5e83-9335-12a62a9245bf
  https://prove2.me/theorems/70d6f185-4c56-5e83-9335-12a62a9245bf
Statement by vincentmele, published 2026-12-22 13:33 UTC.
Proof used: accepted submission 147dea79-eb49-42aa-8710-4dd25f53b7c2 by vincentmele,
  submitted 2026-12-22 13:35 UTC, accepted 2026-12-22 13:36 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shift_with_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shift_with_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page
import Batteries.Tactic.Lemma
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shift_with_sum

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.shift_with_sum {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {d : ℝ}
    (hd0 : d ∈ Ioo 0 1) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) /
        DirichletCharacter.LFunction χ (1 + d + I * t)).re ≤ K0 * Real.log (Bt N t) -
      (∑ ρ ∈ Tset hχ t, (analyticOrderNatAt (fShift χ t) ρ : ℂ) / ((d : ℂ) - 1 / 2 - ρ)).re := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shift_with_sum
