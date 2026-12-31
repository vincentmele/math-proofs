/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_sum_range_le`, Prove2Me theorem 9abeae48-147d-5fea-b710-ce90bcf61e4a
  https://prove2.me/theorems/9abeae48-147d-5fea-b710-ce90bcf61e4a
Statement by vincentmele, published 2026-12-22 13:24 UTC.
Proof used: accepted submission ad8e26d1-b19c-4953-8a81-adbc225a9320 by vincentmele,
  submitted 2026-12-22 13:29 UTC, accepted 2026-12-22 13:30 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_range_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_range_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_range_le

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Finset Filter Asymptotics MeasureTheory Set

open scoped LSeries.notation

variable {N : ℕ}

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_sum_range_le [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range n, χ k‖ ≤ N := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_range_le
