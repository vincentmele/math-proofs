/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245d_kappa_prod_lo`, Prove2Me theorem 3bb77d2c-6779-531d-a154-fa63a32d41b6
  https://prove2.me/theorems/3bb77d2c-6779-531d-a154-fa63a32d41b6
Statement by vincentmele, published 2026-12-27 01:34 UTC.
Proof used: accepted submission 7fc6c604-7d20-4082-900b-6b0aa41197dd by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:56 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245d_kappa_prod_lo.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245d_kappa_prod_lo`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245d_kappa_prod_lo

namespace L2MinusVanishing

theorem p245d_kappa_prod_lo :
    (6351 / 10000 : ℝ) < ∏ ℓ ∈ Finset.range 8192, (if ℓ.Prime ∧ 5 ≤ ℓ then (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245d_kappa_prod_lo

end L2MinusVanishing
