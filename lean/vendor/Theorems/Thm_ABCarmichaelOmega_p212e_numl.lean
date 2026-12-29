/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212e_numl`, Prove2Me theorem 828fbf1e-c447-5d1e-9639-e70dc341aa3a
  https://prove2.me/theorems/828fbf1e-c447-5d1e-9639-e70dc341aa3a
Statement by vincentmele, published 2026-12-25 00:38 UTC.
Proof used: accepted submission 95b552a1-8cdc-4f07-92ff-e25cebdc7a47 by vincentmele,
  submitted 2026-12-25 00:59 UTC, accepted 2026-12-25 01:00 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212e_numl.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_numl`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_numl
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_numl (N k n' m : ℕ) (D : ℝ) (hD : 0 < D) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn' : n' + 4 * k = N) (h4 : 4 * m ≤ n') (h36 : 36 * k ≤ N)
    (hlog : Real.log (40 * ((k : ℝ) + 1)) + Real.log D + 1 ≤ (m : ℝ) / 8) :
    40 * ((k : ℝ) + 1) * D * Real.sqrt m *
      Real.exp (-(((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * N - ((N - n' : ℕ) : ℝ)))) ≤ 1 := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_numl

end ABCarmichaelOmega
