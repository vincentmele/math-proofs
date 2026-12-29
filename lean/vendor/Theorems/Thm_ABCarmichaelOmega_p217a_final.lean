/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217a_final`, Prove2Me theorem 6d90c66e-df49-50d9-8887-0caf1732cedb
  https://prove2.me/theorems/6d90c66e-df49-50d9-8887-0caf1732cedb
Statement by vincentmele, published 2026-12-25 04:34 UTC.
Proof used: accepted submission 7ae91d78-e609-4601-942a-5495011f2f36 by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:42 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217a_final.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_final`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217a_final
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217a_final (x α η ε CL L nn : ℝ) (R k : ℕ) (hx : 1 < x) (hη : 0 < η) (hCL : 0 ≤ CL)
    (hy : 1 < x ^ α)
    (hR1 : x ^ α * Real.log x ≤ R) (hR2 : (R : ℝ) ≤ x ^ (1 - η))
    (hk : (k : ℝ) ≤ Real.log x)
    (hnn1 : 4 * x ^ (1 - η) ≤ nn) (hnn2 : nn ≤ x)
    (hL : 1 ≤ L) (hlogL : Real.log L ≤ (CL + 1) * x ^ α)
    (hB1 : 1 / x ^ α + Real.log (x / nn) / (η * Real.log x) +
      (CL + 2) / (η * (Real.log x) ^ 2) ≤ ε)
    (hB2 : Real.log (10 * ((k : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α) :
    Real.exp ((1 - ε) * R * Real.log (x / R)) ≤
      (nn / R) ^ (R - k) / (10 * L * ((k : ℝ) + 1) * Real.sqrt R) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_final

end ABCarmichaelOmega
