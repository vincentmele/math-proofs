/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.shiftOne_bound`, Prove2Me theorem d9ba69bd-8b60-542e-b4dc-7abfa8c9c145
  https://prove2.me/theorems/d9ba69bd-8b60-542e-b4dc-7abfa8c9c145
Statement by vincentmele, published 2026-12-22 13:31 UTC.
Proof used: accepted submission 3da2e350-0624-41be-8b1c-dd86754e6a49 by vincentmele,
  submitted 2026-12-22 13:33 UTC, accepted 2026-12-22 13:34 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftOne_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftOne_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Batteries.Tactic.Lemma
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftOne_bound

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric

open scoped LSeries.notation ArithmeticFunction.Moebius

variable {N : ℕ} [NeZero N]

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.shiftOne_bound {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {d : ℝ}
    (hd0 : d ∈ Ioo 0 1) {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + d + I * ρ.im) /
        DirichletCharacter.LFunction χ (1 + d + I * ρ.im)).re ≤
      K0 * Real.log (Bt N ρ.im) + 4 - 1 / (1 + d - ρ.re) := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_shiftOne_bound
