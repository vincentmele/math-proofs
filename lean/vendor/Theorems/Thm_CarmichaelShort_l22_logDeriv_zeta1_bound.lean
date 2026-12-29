/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.l22_logDeriv_zeta1_bound`, Prove2Me theorem d40eedac-f610-50f5-a5bc-abbe1be9af46
  https://prove2.me/theorems/d40eedac-f610-50f5-a5bc-abbe1be9af46
Statement by vincentmele, published 2026-12-23 05:19 UTC.
Proof used: accepted submission 0653f843-4e4d-4f84-afbf-046addf1398f by vincentmele,
  submitted 2026-12-23 06:21 UTC, accepted 2026-12-23 06:22 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_l22_logDeriv_zeta1_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 05:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_l22_logDeriv_zeta1_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_l22_logDeriv_zeta1_bound
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem l22_logDeriv_zeta1_bound (hGRH : ABCarmichael.GRHStatement) (σ t : ℝ) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ‖logDeriv riemannZeta₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (9 * (4 + |t|) ^ 2) / (σ - 1 / 2) ^ 2 := by
  p2m_close @P2MRelease.sol_CarmichaelShort_l22_logDeriv_zeta1_bound

end CarmichaelShort
