/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217e_numk`, Prove2Me theorem 85f3ece0-03a7-5181-8bdc-b89f4877334a
  https://prove2.me/theorems/85f3ece0-03a7-5181-8bdc-b89f4877334a
Statement by vincentmele, published 2026-12-25 04:38 UTC.
Proof used: accepted submission 662c0599-8ecf-4835-b208-25f53d3f0866 by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:41 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217e_numk.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_numk`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217e_numk
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217e_numk (x : ℝ) (N k n' m : ℕ) (hx : 1 < x) (hlam : 0 < Real.log x) (hN : 0 < N)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hn' : n' + 4 * k = N) (h4 : 4 * m ≤ n')
    (hρ : 16 * (k : ℝ) * m ≤ 0.24 * n')
    (hKb : 60 * ((k : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ k ≤ 1) :
    ((1 - 2 * ((m : ℝ) / n')) ^ (N - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * (15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((k : ℝ) + 1) * Real.sqrt m) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_numk

end ABCarmichaelOmega
