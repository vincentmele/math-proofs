/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.binomial_mode`, Prove2Me theorem 03a1c384-65fc-5b92-9bc5-e564e3cde038
  https://prove2.me/theorems/03a1c384-65fc-5b92-9bc5-e564e3cde038
Statement by vincentmele, published 2026-12-25 00:26 UTC.
Proof used: accepted submission b9681eba-cab7-44c2-af2d-29b9c50b4e65 by vincentmele,
  submitted 2026-12-25 00:40 UTC, accepted 2026-12-25 00:41 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_binomial_mode.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_binomial_mode`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_binomial_mode
open ABCarmichael

namespace ABCarmichaelOmega

theorem binomial_mode (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    3 / (20 * Real.sqrt m) ≤
      (n.choose m : ℝ) * ((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_binomial_mode

end ABCarmichaelOmega
