/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245d_kappa_multipliable`, Prove2Me theorem c582f877-436b-5940-8293-9ba58f281163
  https://prove2.me/theorems/c582f877-436b-5940-8293-9ba58f281163
Statement by vincentmele, published 2026-12-27 01:31 UTC.
Proof used: accepted submission 7f9c29fa-ed58-42df-8599-9fe38e961930 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245d_kappa_multipliable.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245d_kappa_multipliable`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245d_kappa_multipliable

namespace L2MinusVanishing

theorem p245d_kappa_multipliable :
    Multipliable (fun ℓ : ℕ => if ℓ.Prime ∧ 5 ≤ ℓ then
      (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245d_kappa_multipliable

end L2MinusVanishing
