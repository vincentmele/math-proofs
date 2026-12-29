/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_polylog`, Prove2Me theorem 3faa7dea-1e34-58ac-bf21-55ce67f1de7d
  https://prove2.me/theorems/3faa7dea-1e34-58ac-bf21-55ce67f1de7d
Statement by vincentmele, published 2026-12-27 01:38 UTC.
Proof used: accepted submission ccd736d8-e84f-4cfb-ab86-cf6666c67d7a by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_polylog.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_polylog`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_polylog

namespace L2MinusVanishing

theorem p245e_fl_polylog (m : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 2 ≤ y → ∀ D : Finset ℕ,
    (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y) →
      ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d ≤ M * Real.log y ^ m := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_polylog

end L2MinusVanishing
