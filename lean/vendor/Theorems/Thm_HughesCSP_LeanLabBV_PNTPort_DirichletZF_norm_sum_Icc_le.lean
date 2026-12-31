/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_sum_Icc_le`, Prove2Me theorem 63f61ee7-45c3-5146-b628-29a0792d6e76
  https://prove2.me/theorems/63f61ee7-45c3-5146-b628-29a0792d6e76
Statement by vincentmele, published 2026-12-22 13:24 UTC.
Proof used: accepted submission 2c6bcab5-4330-4ccc-a38d-f04c52d8a42c by vincentmele,
  submitted 2026-12-22 13:29 UTC, accepted 2026-12-22 13:30 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_Icc_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_Icc_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_Icc_le

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Finset Filter Asymptotics MeasureTheory Set

open scoped LSeries.notation

variable {N : ℕ}

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.norm_sum_Icc_le [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ k‖ ≤ N := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_norm_sum_Icc_le
