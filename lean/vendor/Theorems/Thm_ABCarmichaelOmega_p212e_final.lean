/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212e_final`, Prove2Me theorem 9a1048e2-bf4d-5b74-abd2-f0eeeebdbb99
  https://prove2.me/theorems/9a1048e2-bf4d-5b74-abd2-f0eeeebdbb99
Statement by vincentmele, published 2026-12-25 00:39 UTC.
Proof used: accepted submission 5dca21da-a7ff-4afa-ac79-2942f15114e3 by vincentmele,
  submitted 2026-12-25 01:03 UTC, accepted 2026-12-25 01:06 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212e_final.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_final`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_final
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_final (x α ε CL L nn : ℝ) (R k : ℕ) (hx : 1 < x) (hα : 0 < α) (hCL : 0 ≤ CL)
    (hy : 1 < x ^ α)
    (hR1 : x ^ α * Real.log x ≤ R) (hR2 : (R : ℝ) ≤ x ^ (1 - α))
    (hk : (k : ℝ) ≤ Real.log x)
    (hnn1 : 4 * x ^ (1 - α) ≤ nn) (hnn2 : nn ≤ x)
    (hL : 1 ≤ L) (hlogL : Real.log L ≤ (CL + 1) * x ^ α)
    (hB1 : 1 / x ^ α + Real.log (x / nn) / (α * Real.log x) +
      (CL + 2) / (α * (Real.log x) ^ 2) ≤ ε)
    (hB2 : Real.log (10 * ((k : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α) :
    Real.exp ((1 - ε) * R * Real.log (x / R)) ≤
      (nn / R) ^ (R - k) / (10 * L * ((k : ℝ) + 1) * Real.sqrt R) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_final

end ABCarmichaelOmega
