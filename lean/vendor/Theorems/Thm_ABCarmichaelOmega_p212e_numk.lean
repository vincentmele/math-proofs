/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212e_numk`, Prove2Me theorem 0f870ad3-6831-5077-bbdf-bd0e35d51254
  https://prove2.me/theorems/0f870ad3-6831-5077-bbdf-bd0e35d51254
Statement by vincentmele, published 2026-12-25 00:37 UTC.
Proof used: accepted submission 19dcbd22-54e1-4baa-bbb9-e5f2449f101c by vincentmele,
  submitted 2026-12-25 00:58 UTC, accepted 2026-12-25 00:59 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212e_numk.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_numk`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_numk
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_numk (x : ℝ) (N k n' m : ℕ) (hx : 1 < x) (hlam : 0 < Real.log x) (hN : 0 < N)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hn' : n' + 4 * k = N) (h4 : 4 * m ≤ n')
    (hρ : 16 * (k : ℝ) * m ≤ 0.18 * n')
    (hKb : 60 * ((k : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ k ≤ 1) :
    ((1 - 2 * ((m : ℝ) / n')) ^ (N - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * (15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((k : ℝ) + 1) * Real.sqrt m) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_numk

end ABCarmichaelOmega
