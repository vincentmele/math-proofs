/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.l22_logDeriv_LFunction_bound`, Prove2Me theorem dcaa333f-35d3-5a4e-ab9b-8fa330b0c45d
  https://prove2.me/theorems/dcaa333f-35d3-5a4e-ab9b-8fa330b0c45d
Statement by vincentmele, published 2026-12-23 05:19 UTC.
Proof used: accepted submission 17cfc8b0-49d1-4660-b4bc-58453ea77810 by vincentmele,
  submitted 2026-12-23 06:20 UTC, accepted 2026-12-23 06:21 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_l22_logDeriv_LFunction_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 05:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_l22_logDeriv_LFunction_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_l22_logDeriv_LFunction_bound
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem l22_logDeriv_LFunction_bound (hGRH : ABCarmichael.GRHStatement)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (σ t : ℝ)
    (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (8 * q * (4 + |t|)) / (σ - 1 / 2) ^ 2 := by
  p2m_close @P2MRelease.sol_CarmichaelShort_l22_logDeriv_LFunction_bound

end CarmichaelShort
