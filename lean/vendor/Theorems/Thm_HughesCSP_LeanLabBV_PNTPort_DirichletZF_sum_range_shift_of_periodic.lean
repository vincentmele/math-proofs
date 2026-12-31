/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.sum_range_shift_of_periodic`, Prove2Me theorem fe158280-62e2-50a4-8789-efaa18cae772
  https://prove2.me/theorems/fe158280-62e2-50a4-8789-efaa18cae772
Statement by vincentmele, published 2026-12-22 13:24 UTC.
Proof used: accepted submission 2a20a640-1de5-4a4d-b8b2-a51f0ab0d25d by vincentmele,
  submitted 2026-12-22 13:28 UTC, accepted 2026-12-22 13:29 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_sum_range_shift_of_periodic.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_sum_range_shift_of_periodic`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_sum_range_shift_of_periodic

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Finset Filter Asymptotics MeasureTheory Set

open scoped LSeries.notation

variable {N : ℕ}

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.sum_range_shift_of_periodic {M : Type*} [AddCommGroup M] (f : ℕ → M)
    (hf : ∀ n, f (n + N) = f n) (m : ℕ) :
    ∑ k ∈ range N, f (m + k) = ∑ k ∈ range N, f k := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_sum_range_shift_of_periodic
